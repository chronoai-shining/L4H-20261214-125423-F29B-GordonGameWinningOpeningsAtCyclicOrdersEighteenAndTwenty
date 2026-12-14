import Mathlib

def gordonLegal {G : Type*} [DecidableEq G] (advance : G → G → G)
    (current : G) (visited used : Finset G) (step : G) : Prop :=
  step ∉ used ∧ advance current step ∉ visited

def gordonWins {G : Type*} [DecidableEq G] (advance : G → G → G) :
    ℕ → G → Finset G → Finset G → Prop
  | 0, _, _, _ => False
  | fuel + 1, current, visited, used =>
      ∃ step, gordonLegal advance current visited used step ∧
        ¬ gordonWins advance fuel (advance current step)
          (insert (advance current step) visited) (insert step used)

def gordonFirstWins {G : Type*} [Fintype G] [DecidableEq G]
    (advance : G → G → G) (identity : G) : Prop :=
  gordonWins advance (Fintype.card G) identity {identity} ∅

def gordonOpeningWins (n : ℕ) (d : ZMod n) : Prop :=
  d ≠ 0 ∧ ¬ gordonWins (G := ZMod n) (· + ·) (n-1) d {0,d} {d}

def gordonPublishedWinningOpenings : Prop :=
  (∀ d : ZMod 18, gordonOpeningWins 18 d ↔ d ∈ ({6,9,12} : Finset (ZMod 18))) ∧
  (∀ d : ZMod 20, gordonOpeningWins 20 d ↔ d.val % 2 = 1 ∨ d = 10)

def gordonPublishedCyclicExtension : Prop :=
  ¬ gordonWins (G := ZMod 21) (· + ·) 21 0 {0} ∅ ∧
  gordonWins (G := ZMod 22) (· + ·) 22 0 {0} ∅ ∧
  ¬ gordonWins (G := ZMod 23) (· + ·) 23 0 {0} ∅

def gordonAffinePolicy {n : ℕ} (a b : ZMod n) :
    Bool → ℕ → ZMod n → Finset (ZMod n) → Finset (ZMod n) → ZMod n → Prop
  | winnerToMove, 0, _, _, _, _ => winnerToMove = false
  | true, fuel+1, vertex, visited, used, last =>
      let d := a * last + b
      gordonLegal (· + ·) vertex visited used d ∧
        gordonAffinePolicy a b false fuel (vertex+d) (insert (vertex+d) visited) (insert d used) d
  | false, fuel+1, vertex, visited, used, _ =>
      ∀ d, gordonLegal (· + ·) vertex visited used d →
        gordonAffinePolicy a b true fuel (vertex+d) (insert (vertex+d) visited) (insert d used) d

def gordonAffineWinner (n : ℕ) (a b : ZMod n) : Prop :=
  if n = 10 ∨ n = 12 then
    ∃ opening : ZMod n, opening ≠ 0 ∧
      gordonAffinePolicy a b false (n-1) opening {0,opening} {opening} opening
  else gordonAffinePolicy a b false n 0 {0} ∅ 0

def gordonNoAffineWinner : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 13 → ∀ a b : ZMod n, ¬ gordonAffineWinner n a b

def wishpool_target_prop : Prop :=
  gordonPublishedWinningOpenings
