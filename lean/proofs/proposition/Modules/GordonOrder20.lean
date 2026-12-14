import GordonOpeningCases
import Gordon20Open1Part63
import Gordon20Open2Part14
import Gordon20Open4Part15
import Gordon20Open5Part63
import Gordon20Open10Part63

namespace GordonCertificate

theorem order20_classified :
    ∀ d : ZMod 20, gordonOpeningWins 20 d ↔ d.val % 2 = 1 ∨ d = 10 := by
  apply order20_of_cases
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [opening_iff_computed 1 (by decide) 3 2
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 20 (List.range 20) 19 1 3 2 = false) ↔ _
    have h : evalWins 20 (List.range 20) 19 1 3 2 = _ := state20_1_3000
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 2 (by decide) 5 4
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 20 (List.range 20) 19 2 5 4 = false) ↔ _
    have h : evalWins 20 (List.range 20) 19 2 5 4 = _ := state20_2_1372
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 4 (by decide) 17 16
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 20 (List.range 20) 19 4 17 16 = false) ↔ _
    have h : evalWins 20 (List.range 20) 19 4 17 16 = _ := state20_4_1507
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 5 (by decide) 33 32
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 20 (List.range 20) 19 5 33 32 = false) ↔ _
    have h : evalWins 20 (List.range 20) 19 5 33 32 = _ := state20_5_3073
    rw [h]
    decide +kernel
  · rw [opening_iff_computed 10 (by decide) 1025 1024
      (by unfold Represents; decide +kernel) (by unfold Represents; decide +kernel)]
    change (evalWins 20 (List.range 20) 19 10 1025 1024 = false) ↔ _
    have h : evalWins 20 (List.range 20) 19 10 1025 1024 = _ := state20_10_3073
    rw [h]
    decide +kernel

end GordonCertificate
