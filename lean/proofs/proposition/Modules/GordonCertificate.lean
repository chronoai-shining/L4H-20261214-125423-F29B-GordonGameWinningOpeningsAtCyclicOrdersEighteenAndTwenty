import Target

namespace GordonCertificate

def mark (mask index : ℕ) : ℕ :=
  mask ||| 2 ^ index

private theorem testBit_mark (mask index bit : ℕ) :
    (mark mask index).testBit bit = (mask.testBit bit || decide (index = bit)) := by
  simp [mark, Nat.testBit_or, Nat.testBit_two_pow]

def evalWins (order : ℕ) (steps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, current, visited, used =>
      steps.any fun step =>
        let next := (current + step) % order
        !used.testBit step && !visited.testBit next &&
          !evalWins order steps fuel next (mark visited next) (mark used step)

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

def legalSteps (order current visited used : ℕ) : List ℕ :=
  (List.range order).filter fun step =>
    !used.testBit step && !visited.testBit ((current + step) % order)

def child (order fuel current visited used step : ℕ) : Bool :=
  let next := (current + step) % order
  evalWins order (List.range order) fuel next (mark visited next) (mark used step)

theorem evalWins_eq_legal (order fuel current visited used : ℕ) :
    evalWins order (List.range order) (fuel+1) current visited used =
      (legalSteps order current visited used).any fun step => !child order fuel current visited used step := by
  simp only [evalWins, legalSteps, List.any_filter, child]

theorem winning_reply (order fuel current visited used step : ℕ)
    (hLegal : step ∈ legalSteps order current visited used)
    (hChild : child order fuel current visited used step = false) :
    evalWins order (List.range order) (fuel+1) current visited used = true := by
  rw [evalWins_eq_legal, List.any_eq_true]
  exact ⟨step, hLegal, by simp [hChild]⟩

theorem losing_replies (order fuel current visited used : ℕ) (steps : List ℕ)
    (hSteps : legalSteps order current visited used = steps)
    (hChildren : steps.all (child order fuel current visited used) = true) :
    evalWins order (List.range order) (fuel+1) current visited used = false := by
  rw [evalWins_eq_legal, hSteps, List.any_eq_false]
  intro step hStep
  have hc := List.all_eq_true.mp hChildren step hStep
  simp [hc]

abbrev Checked (order fuel current visited used : ℕ) (winner : Bool) : Prop :=
  evalWins order (List.range order) fuel current visited used = winner

def WinningChildren (order fuel current visited used : ℕ) : List ℕ → Prop
  | [] => True
  | step :: tail => child order fuel current visited used step = true ∧
      WinningChildren order fuel current visited used tail

private theorem winningChildren_all (order fuel current visited used : ℕ) (steps : List ℕ)
    (h : WinningChildren order fuel current visited used steps) :
    steps.all (child order fuel current visited used) = true := by
  induction steps with
  | nil => rfl
  | cons step steps ih =>
    rcases h with ⟨head, tail⟩
    simp only [List.all_cons, head, ih tail, Bool.and_self]

theorem losing_with_all_replies (order fuel current visited used : ℕ) (steps : List ℕ)
    (hLegal : legalSteps order current visited used = steps)
    (hWins : WinningChildren order fuel current visited used steps) :
    Checked order (fuel+1) current visited used false :=
  losing_replies order fuel current visited used steps hLegal
    (winningChildren_all order fuel current visited used steps hWins)

end GordonCertificate
