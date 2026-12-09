-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence
import Mathlib.Tactic.FinCases

open Matrix

open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence in
private theorem mahmoudCodespace_eq {n : ℕ}
    {S : Fin 3 → Fin n → MahmoudStabilizerPair.Pauli}
    {T : Fin 3 → Fin n → Pauli}
    (h : ∀ j i, MahmoudStabilizerPair.pauliMatrix (S j i) =
      pauliMatrix (T j i)) :
    MahmoudStabilizerPair.codespace S = codespace T := by
  have word_eq (j : Fin 3) : MahmoudStabilizerPair.wordOp (S j) = wordOp (T j) := by
    have factors_eq :
        (fun i => MahmoudStabilizerPair.pauliMatrix (S j i)) =
          (fun i => pauliMatrix (T j i)) :=
      funext (h j)
    exact congrArg (MahmoudStabilizerPair.tensorOp (n := n)) factors_eq
  apply Submodule.ext
  intro ψ
  change (∀ j, MahmoudStabilizerPair.wordOp (S j) *ᵥ ψ = ψ) ↔
    (∀ j, wordOp (T j) *ᵥ ψ = ψ)
  simp only [word_eq]

open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have hSA := mahmoudCodespace_eq (S := MahmoudStabilizerPair.SA) (T := SA) (by
    intro j i
    fin_cases j <;> fin_cases i <;> rfl)
  have hSB := mahmoudCodespace_eq (S := MahmoudStabilizerPair.SB) (T := SB) (by
    intro j i
    fin_cases j <;> fin_cases i <;> rfl)
  have hSplus := mahmoudCodespace_eq (S := MahmoudStabilizerPair.Splus) (T := Splus) (by
    intro j i
    fin_cases j <;> fin_cases i <;> rfl)
  have hSminus := mahmoudCodespace_eq (S := MahmoudStabilizerPair.Sminus) (T := Sminus) (by
    intro j i
    fin_cases j <;> fin_cases i <;> rfl)
  unfold wishpool_target_prop
  rw [hSA, hSB, hSplus, hSminus]
  exact result
