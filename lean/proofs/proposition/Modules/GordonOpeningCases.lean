import GordonCertificateBridge
import GordonSymmetry

namespace GordonCertificate

def mulByUnit {n : ℕ} (u : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun a := (u : ZMod n) * a
  invFun a := (↑u⁻¹ : ZMod n) * a
  left_inv a := by
    change (↑u⁻¹ : ZMod n) * ((u : ZMod n) * a) = a
    simp [← mul_assoc]
  right_inv a := by
    change (u : ZMod n) * ((↑u⁻¹ : ZMod n) * a) = a
    simp [← mul_assoc]
  map_add' a b := mul_add _ _ _

theorem open_eq_of_unit {n : ℕ} [NeZero n] (u a : ZMod n) (hu : Nat.Coprime u.val n) :
    gordonOpeningWins n (u*a) ↔ gordonOpeningWins n a := by
  let e := mulByUnit (ZMod.unitOfCoprime u.val hu)
  have h : e a = u*a := by
    change (ZMod.unitOfCoprime u.val hu : ZMod n) * a = u*a
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  simpa only [h] using (opening_equiv e a).symm

theorem opening_iff_computed {n : ℕ} [NeZero n] (a : ZMod n) (ha : a ≠ 0)
    (visited used : ℕ) (hv : Represents visited {0, a}) (hu : Represents used {a}) :
    gordonOpeningWins n a ↔ evalWins n (List.range n) (n-1) a.val visited used = false := by
  unfold gordonOpeningWins
  rw [and_iff_right ha, ← evalWins_correct (List.range n) (by simp) (n-1) a {0,a} {a} visited used hv hu]
  exact Bool.eq_false_iff.symm

theorem representative18 (d : ZMod 18) :
    d = 0 ∨ ∃ r ∈ ([1,2,3,6,9] : List (ZMod 18)),
      ∃ u : ZMod 18, Nat.Coprime u.val 18 ∧ u*r = d ∧
      (d ∈ ({6,9,12} : Finset (ZMod 18)) ↔ r ∈ ({6,9,12} : Finset (ZMod 18))) := by
  revert d
  decide +kernel

theorem representative20 (d : ZMod 20) :
    d = 0 ∨ ∃ r ∈ ([1,2,4,5,10] : List (ZMod 20)),
      ∃ u : ZMod 20, Nat.Coprime u.val 20 ∧ u*r = d ∧
      ((d.val % 2 = 1 ∨ d = 10) ↔ (r.val % 2 = 1 ∨ r = 10)) := by
  revert d
  decide +kernel

theorem order18_of_cases
    (checks : ∀ r ∈ ([1,2,3,6,9] : List (ZMod 18)),
      gordonOpeningWins 18 r ↔ r ∈ ({6,9,12} : Finset (ZMod 18))) :
    ∀ d : ZMod 18, gordonOpeningWins 18 d ↔ d ∈ ({6,9,12} : Finset (ZMod 18)) := by
  intro d
  rcases representative18 d with rfl | ⟨r, hr, u, hu, h, hClass⟩
  · simp [gordonOpeningWins] <;> decide +kernel
  · rw [← h]
    exact (open_eq_of_unit u r hu).trans ((checks r hr).trans (h ▸ hClass).symm)

theorem order20_of_cases
    (checks : ∀ r ∈ ([1,2,4,5,10] : List (ZMod 20)),
      gordonOpeningWins 20 r ↔ r.val % 2 = 1 ∨ r = 10) :
    ∀ d : ZMod 20, gordonOpeningWins 20 d ↔ d.val % 2 = 1 ∨ d = 10 := by
  intro d
  rcases representative20 d with rfl | ⟨r, hr, u, hu, h, hClass⟩
  · simp [gordonOpeningWins] <;> decide +kernel
  · rw [← h]
    exact (open_eq_of_unit u r hu).trans ((checks r hr).trans (h ▸ hClass).symm)

end GordonCertificate
