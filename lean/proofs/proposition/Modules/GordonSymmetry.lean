import Target

namespace GordonCertificate

private theorem legal_equiv {G : Type*} [DecidableEq G] (advance : G → G → G)
    (e : G ≃ G) (h : ∀ x y, e (advance x y) = advance (e x) (e y))
    (v : G) (visited used : Finset G) (step : G) :
    gordonLegal advance v visited used step ↔
      gordonLegal advance (e v) (visited.map e.toEmbedding) (used.map e.toEmbedding) (e step) := by
  have hStep : e step ∈ used.map e.toEmbedding ↔ step ∈ used :=
    by simp
  have hVertex : advance (e v) (e step) ∈ visited.map e.toEmbedding ↔
      advance v step ∈ visited := by
    rw [← h]
    simp
  unfold gordonLegal
  rw [hStep, hVertex]

theorem wins_equiv {G : Type*} [DecidableEq G] (advance : G → G → G)
    (e : G ≃ G) (h : ∀ x y, e (advance x y) = advance (e x) (e y))
    (fuel : ℕ) (v : G) (visited used : Finset G) :
    gordonWins advance fuel v visited used ↔
      gordonWins advance fuel (e v) (visited.map e.toEmbedding) (used.map e.toEmbedding) := by
  induction fuel generalizing v visited used with
  | zero => simp [gordonWins]
  | succ fuel ih =>
    simp only [gordonWins]
    have hSame (step : G) :
        gordonWins advance fuel (advance v step) (insert (advance v step) visited) (insert step used) ↔
          gordonWins advance fuel (advance (e v) (e step))
            (insert (advance (e v) (e step)) (visited.map e.toEmbedding))
            (insert (e step) (used.map e.toEmbedding)) := by
      simpa only [Finset.map_insert, Equiv.toEmbedding_apply, h] using
        ih (advance v step) (insert (advance v step) visited) (insert step used)
    constructor
    · rintro ⟨step, hLegal, hWin⟩
      exact ⟨e step, (legal_equiv advance e h v visited used step).mp hLegal,
        fun hw => hWin ((hSame step).mpr hw)⟩
    · rintro ⟨move, hLegal, hWin⟩
      obtain ⟨step, rfl⟩ := e.surjective move
      exact ⟨step, (legal_equiv advance e h v visited used step).mpr hLegal,
        fun hw => hWin ((hSame step).mp hw)⟩

theorem opening_equiv {n : ℕ} (e : ZMod n ≃+ ZMod n) (d : ZMod n) :
    gordonOpeningWins n d ↔ gordonOpeningWins n (e d) := by
  unfold gordonOpeningWins
  have hZero : e d = 0 ↔ d = 0 := e.map_eq_zero_iff
  have hWin := wins_equiv (G := ZMod n) (· + ·) e.toEquiv e.map_add (n - 1) d {0, d} {d}
  have hWin' : gordonWins (· + ·) (n - 1) d {0, d} {d} ↔
      gordonWins (· + ·) (n - 1) (e d) {0, e d} {e d} := by
    simpa only [Finset.map_insert, Finset.map_singleton, AddEquiv.toEquiv_eq_coe,
      Equiv.toEmbedding_apply, AddEquiv.coe_toEquiv, map_zero] using hWin
  exact and_congr (not_congr hZero.symm) (not_congr hWin')

end GordonCertificate
