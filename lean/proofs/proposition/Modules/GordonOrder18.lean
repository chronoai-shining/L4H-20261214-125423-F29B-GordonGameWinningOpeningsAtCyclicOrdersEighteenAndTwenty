import GordonOpeningCases
import Gordon18Open1Part02
import Gordon18Open2Part02
import Gordon18Open3Part02
import Gordon18Open6Part08
import Gordon18Open9Part08

namespace GordonCertificate

theorem order18_classified :
    ∀ d : ZMod 18, gordonOpeningWins 18 d ↔ d ∈ ({6,9,12} : Finset (ZMod 18)) := by
  apply order18_of_cases
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [opening_iff_computed 1 (by decide) 3 2
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 18 (List.range 18) 17 1 3 2 = false) ↔ _
    have h : evalWins 18 (List.range 18) 17 1 3 2 = _ := state18_1_155
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 2 (by decide) 5 4
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 18 (List.range 18) 17 2 5 4 = false) ↔ _
    have h : evalWins 18 (List.range 18) 17 2 5 4 = _ := state18_2_158
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 3 (by decide) 9 8
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 18 (List.range 18) 17 3 9 8 = false) ↔ _
    have h : evalWins 18 (List.range 18) 17 3 9 8 = _ := state18_3_157
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 6 (by decide) 65 64
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 18 (List.range 18) 17 6 65 64 = false) ↔ _
    have h : evalWins 18 (List.range 18) 17 6 65 64 = _ := state18_6_275
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 9 (by decide) 513 512
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 18 (List.range 18) 17 9 513 512 = false) ↔ _
    have h : evalWins 18 (List.range 18) 17 9 513 512 = _ := state18_9_261
    rw [h]
    decide +kernel

end GordonCertificate
