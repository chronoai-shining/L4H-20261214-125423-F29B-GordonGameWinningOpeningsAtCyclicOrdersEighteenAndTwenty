import GordonCertificate

namespace GordonCertificate

private def legalNow (order current visited used step : ℕ) : Bool :=
  decide (step < order) && !used.testBit step && !visited.testBit ((current + step) % order)

private theorem mem_legalSteps_iff (order current visited used step : ℕ) :
    step ∈ legalSteps order current visited used ↔ legalNow order current visited used step = true := by
  simp [legalSteps, legalNow, Bool.and_eq_true, and_assoc]

def checkDirect (order : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Option ℕ
  | 0, _, _, _, wanted, code => if wanted then none else some code
  | fuel + 1, current, visited, used, true, code =>
      let step := code % 32
      if legalNow order current visited used step then
        let next := (current + step) % order
        checkDirect order fuel next (mark visited next) (mark used step) false (code / 32)
      else none
  | fuel + 1, current, visited, used, false, code =>
      (legalSteps order current visited used).foldlM (fun input step =>
        let next := (current + step) % order
        checkDirect order fuel next (mark visited next) (mark used step) true input) code

private theorem foldlM_option_sound {α β : Type} (steps : List α) (certify : β → α → Option β)
    (valid : α → Prop) (hsound : ∀ code result step, certify code step = some result → valid step)
    (code result : β) (h : steps.foldlM certify code = some result) :
    ∀ step ∈ steps, valid step := by
  induction steps generalizing code with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases he : certify code first with
    | none => simp [he] at h
    | some remaining =>
      simp only [he] at h
      intro step hstep
      rcases List.mem_cons.mp hstep with rfl | hmem
      · exact hsound code remaining step he
      · exact ih remaining h step hmem

theorem checkDirect_sound (order fuel current visited used : ℕ) (wanted : Bool)
    (code rest : ℕ)
    (h : checkDirect order fuel current visited used wanted code = some rest) :
    Checked order fuel current visited used wanted := by
  induction fuel generalizing current visited used wanted code rest with
  | zero =>
    cases wanted
    · rfl
    · simp [checkDirect] at h
  | succ fuel ih =>
    cases wanted
    · rw [checkDirect] at h
      apply losing_replies order fuel current visited used (legalSteps order current visited used) rfl
      refine List.all_eq_true.mpr ?_
      exact foldlM_option_sound (legalSteps order current visited used) _
        (fun step => child order fuel current visited used step = true)
        (fun input result step he => ih _ _ _ true input result he) code rest h
    · by_cases hstep : legalNow order current visited used (code % 32) = true
      · simp only [checkDirect, hstep, ite_true] at h
        exact winning_reply order fuel current visited used (code % 32)
          ((mem_legalSteps_iff _ _ _ _ _).mpr hstep) (ih _ _ _ false (code / 32) rest h)
      · simp [checkDirect, hstep] at h

end GordonCertificate
