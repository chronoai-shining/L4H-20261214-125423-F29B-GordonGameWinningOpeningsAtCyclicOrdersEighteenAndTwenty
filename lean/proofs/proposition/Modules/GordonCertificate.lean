import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits

namespace GordonCertificate

def mark (mask index : ℕ) : ℕ :=
  mask ||| 2 ^ index

def evalWins (order : ℕ) (steps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, current, visited, used =>
      steps.any fun step =>
        let next := (current + step) % order
        !used.testBit step && !visited.testBit next &&
          !evalWins order steps fuel next (mark visited next) (mark used step)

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
