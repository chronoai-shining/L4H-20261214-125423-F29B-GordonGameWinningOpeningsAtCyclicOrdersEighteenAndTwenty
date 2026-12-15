import GordonCertificate

namespace GordonCertificate

/-- In the rotated mask, bit `i` records whether the destination of step `i` was visited. -/
private def rotatedVisited (order current visited : ℕ) : ℕ :=
  let c := current % order
  let v := visited % (2 ^ order)
  (v >>> c) ||| (v <<< (order - c))

private theorem rotatedVisited_bit (order current visited i : ℕ) (hi : i < order) :
    (rotatedVisited order current visited).testBit i = visited.testBit ((current + i) % order) := by
  have ho : 0 < order := by omega
  let c := current % order
  have hc : c < order := Nat.mod_lt _ ho
  have he : (current + i) % order = (c + i) % order := by
    rw [Nat.add_mod current i order, Nat.mod_eq_of_lt hi]
  simp only [rotatedVisited, ← show c = current % order from rfl, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  rw [he]
  by_cases hb : c + i < order
  · have hnot : ¬ order - c ≤ i := by omega
    rw [Nat.mod_eq_of_lt hb]
    simp [hb, hnot]
  · have hp : order - c ≤ i := by omega
    have hh : i - (order - c) < order := by omega
    have hm : (c + i) % order = i - (order - c) := by
      have h : order ≤ c + i := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : c + i - order < order)]
      omega
    simp [hb, hp, hh, hm]

private def scanAvailable : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, start, mask =>
    if mask = 0 then [] else
      let rest := scanAvailable n (start + 1) (mask >>> 1)
      if mask.testBit 0 then start :: rest else rest

private theorem scanAvailable_eq (n start mask : ℕ) :
    scanAvailable n start mask = (List.range' start n).filter (fun i => mask.testBit (i - start)) := by
  induction n generalizing start mask with
  | zero => rfl
  | succ n ih =>
    by_cases hz : mask = 0
    · simp [scanAvailable, hz]
    · rw [scanAvailable, ite_eq_right hz, List.range'_succ, List.filter_cons, ih, Nat.sub_self]
      have he : ((List.range' (start + 1) n).filter
          (fun i => (mask >>> 1).testBit (i - (start + 1)))) =
          ((List.range' (start + 1) n).filter (fun i => mask.testBit (i - start))) := by
        apply List.filter_congr
        intro i hi
        simp only [Nat.testBit_shiftRight]
        obtain ⟨j, _, he⟩ := List.mem_range'.mp hi
        congr 1
        omega
      rw [he]

private def scanLegalSteps (order current visited used : ℕ) : List ℕ :=
  let all := 2 ^ order - 1
  let bad := used ||| rotatedVisited order current visited
  scanAvailable order 0 (all ^^^ (bad &&& all))

private theorem scanLegalSteps_eq (order current visited used : ℕ) :
    scanLegalSteps order current visited used = legalSteps order current visited used := by
  unfold scanLegalSteps legalSteps
  rw [scanAvailable_eq, ← List.range_eq_range']
  apply List.filter_congr
  intro i hi
  have hn := List.mem_range.mp hi
  simp only [Nat.sub_zero, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_and,
    Nat.testBit_or, hn, decide_true, Bool.and_true, rotatedVisited_bit _ _ _ _ hn]
  cases used.testBit i <;> cases visited.testBit ((current + i) % order) <;> rfl

private def legalNow (order current visited used step : ℕ) : Bool :=
  decide (step < order) && !used.testBit step && !visited.testBit ((current + step) % order)

private theorem mem_legalSteps_iff (order current visited used step : ℕ) :
    step ∈ legalSteps order current visited used ↔ legalNow order current visited used step = true := by
  simp [legalSteps, legalNow, Bool.and_eq_true, and_assoc]

/-- Read five bits per winning reply and visit losing replies in increasing step order. -/
def checkScan (order : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Option ℕ
  | 0, _, _, _, wanted, code => if wanted then none else some code
  | fuel + 1, current, visited, used, true, code =>
      let step := code &&& 31
      if legalNow order current visited used step then
        let next := (current + step) % order
        checkScan order fuel next (mark visited next) (mark used step) false (code >>> 5)
      else none
  | fuel + 1, current, visited, used, false, code =>
      (scanLegalSteps order current visited used).foldlM (fun input step =>
        let next := (current + step) % order
        checkScan order fuel next (mark visited next) (mark used step) true input) code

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

theorem checkScan_sound (order fuel current visited used : ℕ) (wanted : Bool)
    (code rest : ℕ)
    (h : checkScan order fuel current visited used wanted code = some rest) :
    Checked order fuel current visited used wanted := by
  induction fuel generalizing current visited used wanted code rest with
  | zero =>
    cases wanted
    · rfl
    · simp [checkScan] at h
  | succ fuel ih =>
    cases wanted
    · rw [checkScan, scanLegalSteps_eq] at h
      apply losing_replies order fuel current visited used (legalSteps order current visited used) rfl
      refine List.all_eq_true.mpr ?_
      exact foldlM_option_sound (legalSteps order current visited used) _
        (fun step => child order fuel current visited used step = true)
        (fun input result step he => ih _ _ _ true input result he) code rest h
    · by_cases hstep : legalNow order current visited used (code &&& 31) = true
      · simp only [checkScan, hstep, ite_true] at h
        exact winning_reply order fuel current visited used (code &&& 31)
          ((mem_legalSteps_iff _ _ _ _ _).mpr hstep) (ih _ _ _ false (code >>> 5) rest h)
      · simp [checkScan, hstep] at h

end GordonCertificate
