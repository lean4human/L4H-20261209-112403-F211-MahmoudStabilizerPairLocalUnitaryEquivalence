import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup

open Matrix
open scoped BigOperators

inductive MahmoudStabilizerPair.Pauli
  | I | X | Y | Z

open MahmoudStabilizerPair.Pauli

def MahmoudStabilizerPair.qubitX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def MahmoudStabilizerPair.qubitZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

noncomputable def MahmoudStabilizerPair.pauliMatrix :
    MahmoudStabilizerPair.Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | I => 1
  | X => MahmoudStabilizerPair.qubitX
  | Y => Complex.I • (MahmoudStabilizerPair.qubitX * MahmoudStabilizerPair.qubitZ)
  | Z => MahmoudStabilizerPair.qubitZ

/-- The product operator in the computational basis. -/
def MahmoudStabilizerPair.tensorOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

/-- The tensor product of the Pauli matrices in a word, from left to right. -/
noncomputable def MahmoudStabilizerPair.wordOp {n : ℕ}
    (g : Fin n → MahmoudStabilizerPair.Pauli) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  MahmoudStabilizerPair.tensorOp fun i => MahmoudStabilizerPair.pauliMatrix (g i)

/-- The permutation with action `(Pσ ψ)(x) = ψ(x ∘ σ)`. -/
def MahmoudStabilizerPair.qubitPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => if y = x ∘ σ then 1 else 0

/-- The joint `+1` eigenspace of the three stabilizer generators. -/
noncomputable def MahmoudStabilizerPair.codespace {n : ℕ}
    (S : Fin 3 → Fin n → MahmoudStabilizerPair.Pauli) :
    Submodule ℂ ((Fin n → Fin 2) → ℂ) where
  carrier := {ψ | ∀ j, MahmoudStabilizerPair.wordOp (S j) *ᵥ ψ = ψ}
  add_mem' := by
    intro a b ha hb j
    rw [Matrix.mulVec_add, ha j, hb j]
  zero_mem' := by
    intro j
    exact Matrix.mulVec_zero _
  smul_mem' := by
    intro c a ha j
    rw [Matrix.mulVec_smul, ha j]

def MahmoudStabilizerPair.SA : Fin 3 → Fin 5 → MahmoudStabilizerPair.Pauli :=
  ![![Z, Z, Z, Z, I], ![X, X, I, I, X], ![I, I, X, X, X]]

def MahmoudStabilizerPair.SB : Fin 3 → Fin 5 → MahmoudStabilizerPair.Pauli :=
  ![![Z, Z, I, Z, X], ![X, I, Z, X, I], ![I, X, X, Y, I]]

def MahmoudStabilizerPair.Splus : Fin 3 → Fin 6 → MahmoudStabilizerPair.Pauli :=
  ![![X, X, I, I, X, X], ![I, I, X, X, X, X], ![Z, Z, Z, Z, I, X]]

def MahmoudStabilizerPair.Sminus : Fin 3 → Fin 6 → MahmoudStabilizerPair.Pauli :=
  ![![X, X, Z, X, I, I], ![Z, Z, X, Y, I, I], ![I, Z, Z, Z, X, X]]

/-- A permutation followed by single-qubit unitaries maps one codespace onto the other. -/
def MahmoudStabilizerPair.Equivalent {n : ℕ}
    (C D : Submodule ℂ ((Fin n → Fin 2) → ℂ)) : Prop :=
  ∃ (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (σ : Equiv.Perm (Fin n)),
    C.map (Matrix.toLin' (MahmoudStabilizerPair.tensorOp
      (fun i => (U i : Matrix (Fin 2) (Fin 2) ℂ)) *
      MahmoudStabilizerPair.qubitPermutation σ)) = D

/-- The positive answer for at least one of the two pairs in Question 5.4, first part. -/
def wishpool_target_prop : Prop :=
  MahmoudStabilizerPair.Equivalent
    (MahmoudStabilizerPair.codespace MahmoudStabilizerPair.SA)
    (MahmoudStabilizerPair.codespace MahmoudStabilizerPair.SB) ∨
  MahmoudStabilizerPair.Equivalent
    (MahmoudStabilizerPair.codespace MahmoudStabilizerPair.Splus)
    (MahmoudStabilizerPair.codespace MahmoudStabilizerPair.Sminus)
