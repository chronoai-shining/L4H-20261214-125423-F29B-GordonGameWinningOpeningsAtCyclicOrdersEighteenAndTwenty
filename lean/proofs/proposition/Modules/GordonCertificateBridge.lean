import Target
import GordonCertificate

namespace GordonCertificate

private theorem testBit_mark (mask index bit : ℕ) :
    (mark mask index).testBit bit = (mask.testBit bit || decide (index = bit)) := by
  simp [mark, Nat.testBit_or, Nat.testBit_two_pow]

def Represents {order : ℕ} (mask : ℕ) (vertices : Finset (ZMod order)) : Prop :=
  ∀ z : ZMod order, mask.testBit z.val = true ↔ z ∈ vertices

private theorem mark_represents {order : ℕ} [NeZero order]
    {mask : ℕ} {vertices : Finset (ZMod order)} (h : Represents mask vertices)
    (z : ZMod order) : Represents (mark mask z.val) (insert z vertices) := by
  intro x
  rw [testBit_mark, Bool.or_eq_true, decide_eq_true_eq, h, Finset.mem_insert]
  rw [(ZMod.val_injective order).eq_iff, eq_comm (a := z)]
  exact or_comm

theorem evalWins_correct {order : ℕ} [NeZero order] (steps : List ℕ)
    (steps_spec : ∀ s : ℕ, s ∈ steps ↔ s < order) (fuel : ℕ)
    (current : ZMod order) (visited used : Finset (ZMod order))
    (vm um : ℕ) (hv : Represents vm visited) (hu : Represents um used) :
    evalWins order steps fuel current.val vm um = true ↔
      gordonWins (G := ZMod order) (· + ·) fuel current visited used := by
  induction fuel generalizing current visited used vm um with
  | zero => simp [evalWins, gordonWins]
  | succ fuel ih =>
      rw [evalWins, gordonWins, List.any_eq_true]
      have branch (step : ZMod order) :
          ((!um.testBit step.val && !vm.testBit ((current.val + step.val) % order)) &&
            !evalWins order steps fuel ((current.val + step.val) % order)
              (mark vm ((current.val + step.val) % order)) (mark um step.val)) = true ↔
            gordonLegal (· + ·) current visited used step ∧
              ¬ gordonWins (· + ·) fuel (current + step)
                (insert (current + step) visited) (insert step used) := by
        rw [← ZMod.val_add]
        simp only [Bool.and_eq_true, Bool.not_eq_true', gordonLegal]
        rw [← Bool.not_eq_true, ← Bool.not_eq_true, ← Bool.not_eq_true]
        rw [hu, hv, ih _ _ _ _ _ (mark_represents hv _) (mark_represents hu _)]
      constructor
      · rintro ⟨step, hs, hw⟩
        have hlt := (steps_spec step).mp hs
        have he : (step : ZMod order).val = step := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine ⟨(step : ZMod order), (branch _).mp ?_⟩
        simpa only [he] using hw
      · rintro ⟨step, h⟩
        exact ⟨step.val, (steps_spec step.val).mpr step.val_lt, (branch step).mpr h⟩

end GordonCertificate
