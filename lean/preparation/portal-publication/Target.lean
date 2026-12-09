import Mathlib

open scoped BigOperators Matrix

/-- `σ^+ = [[0,1],[0,0]]` (printed page 3), on the basis `0 = |↑⟩`, `1 = |↓⟩`. -/
def PronkoFredkin.sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `σ^- = [[0,0],[1,0]]`. -/
def PronkoFredkin.sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Pauli Z in the same basis. -/
def PronkoFredkin.sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `n↑ = ½(1 + σ^z)`. -/
noncomputable def PronkoFredkin.nUp : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + PronkoFredkin.sigmaZ)

/-- `n↓ = ½(1 − σ^z)`. -/
noncomputable def PronkoFredkin.nDown : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - PronkoFredkin.sigmaZ)

/-- The Kronecker product `f 0 ⊗ ⋯ ⊗ f (N−1)` on `(ℂ²)^{⊗N}`, indexed by site
configurations `Fin N → Fin 2`. -/
def PronkoFredkin.tensor (N : ℕ) (f : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  fun y x => ∏ i, f i (y i) (x i)

/-- `A_j`: the one-site operator `A` acting in the `j`th factor, identity elsewhere. -/
def PronkoFredkin.site (N : ℕ) (j : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  PronkoFredkin.tensor N fun i => if i = j then A else 1

/-- `P_{j,j+1}`: the permutation operator exchanging the `j`th and `(j+1)`th copies
(sites mod `N`). -/
def PronkoFredkin.P (N : ℕ) (j : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Equiv.Perm.permMatrix ℂ
    ((Equiv.swap j (finRotate N j)).arrowCongr (Equiv.refl (Fin 2)))

/-- `Π_{j,j+1} = ½(1 − P_{j,j+1})`. -/
noncomputable def PronkoFredkin.Pi (N : ℕ) (j : Fin N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - PronkoFredkin.P N j)

/-- (2.2): `F_{j,j+1,j+2} = n↑_j Π_{j+1,j+2} + Π_{j,j+1} n↓_{j+2}`,
sites mod `N`. -/
noncomputable def PronkoFredkin.F (N : ℕ) (j : Fin N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  PronkoFredkin.site N j PronkoFredkin.nUp * PronkoFredkin.Pi N (finRotate N j) +
    PronkoFredkin.Pi N j * PronkoFredkin.site N (finRotate N (finRotate N j)) PronkoFredkin.nDown

/-- (2.3): `H = Σ_{j=1}^{N} F_{j,j+1,j+2}`. -/
noncomputable def PronkoFredkin.H (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ j, PronkoFredkin.F N j

/-- `C = P_{1,2} ⋯ P_{N−2,N−1} P_{N−1,N}` (printed pages 3–4), the ordered
product over `j = 0, …, N−2`. -/
noncomputable def PronkoFredkin.C (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((List.finRange N).dropLast.map (PronkoFredkin.P N)).prod

/-- `σ^{r}` for `r ∈ {−1, 0, 1}` encoded as `Fin 3` by `r ↦ r + 1`:
`0 ↦ σ^-`, `1 ↦ 1`, `2 ↦ σ^+`. -/
def PronkoFredkin.sigmaPow : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => PronkoFredkin.sigmaMinus
  | 1 => 1
  | 2 => PronkoFredkin.sigmaPlus

/-- (3.1): `Σ^{ε} = Σ_{r ∈ {−1,0,1}^N, Σ r_i = ε} σ₁^{r₁} ⋯ σ_N^{r_N}`;
`Σ^± = Sigma N (±1)`. -/
def PronkoFredkin.Sigma (N : ℕ) (ε : ℤ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ r ∈ (Finset.univ : Finset (Fin N → Fin 3)).filter
      (fun r => (∑ i, (((r i : ℕ) : ℤ) - 1)) = ε),
    PronkoFredkin.tensor N fun i => PronkoFredkin.sigmaPow (r i)

/-- Pronko, §3.1 Conjecture 1 for a periodic chain with three distinct sites per local term. -/
def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ ψ : (Fin N → Fin 2) → ℂ, ψ ≠ 0 → ∀ E c : ℂ,
    (PronkoFredkin.H N).mulVec ψ = E • ψ → (PronkoFredkin.C N).mulVec ψ = c • ψ → c ≠ 1 →
      (PronkoFredkin.Sigma N 1).mulVec ψ = 0 ∧ (PronkoFredkin.Sigma N (-1)).mulVec ψ = 0
