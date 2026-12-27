module

public import Std
public import Mathlib

@[expose] public section


/- Exact auxiliary inequalities for the polygon proof.
   These are conditional arithmetic lemmas, not a formalization of the geometry. -/

namespace NineBoundary

theorem longEdge (r s U L : Nat)
    (hr : 16 ≤ r) (hs : 4*(s*s) ≤ r) (hu : 3*r ≤ 4*U)
    (ha : r*U*(U-L) ≤ 2*(r*r+s*s)) :
    r*r+s*s < 2*(r*L) := by
  sorry

theorem finalContradiction (r s A B : Nat)
    (hs : 2 ≤ s) (hb : s ≤ B) (hr : 4*(B*s) ≤ r)
    (hlo : s*(r-s) ≤ A+B)
    (hhi : A ≤ s*s + (s-1)*r) : False := by
  sorry

theorem bothShortImpossible (r s X B : Nat)
    (hs : 2 ≤ s) (hs' : s ≤ 6) (hb : 2*s ≤ B)
    (hr : 4*B ≤ r) (hx : X = s*s) (hu : r ≤ X) : False := by
  sorry

/-- Arguments are the carry floor(3*{sα}), counts at s,3s, and a length
    (zero unless the entire lower chain is one height-s edge). -/
inductive Side : Nat → Nat → Nat → Nat → Prop where
  | initialR (d c : Nat) (hd : d ≤ 2) (hc : 1 ≤ c) : Side d c c 0
  | vertical : Side 0 1 3 0
  | furtherS (c a b : Nat) (hc : 1 ≤ c) (hb : b ≤ 2) : Side 0 (c+a) (c+b) 0
  | single (l : Nat) (hl : 0 < l) : Side 0 (1/l) (3/l) l

theorem sideGap {d n m l : Nat} (h : Side d n m l) :
    m+d ≤ 3*n+1 ∧ (m+d = 3*n+1 → 2 ≤ l ∧ l ≤ 3) := by
  cases h with
  | single ha =>
    by_cases hb : 3 < l
    · rw [Nat.div_eq_of_lt hb]
      omega
    · have : l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases this with h1|h2|h3
      · subst l
        decide
      · subst l
        decide
      · subst l
        decide
  | _ => omega

theorem forceTwoSingleSides {d n m l d' n' m' l' : Nat}
    (h : Side d n m l) (h' : Side d' n' m' l')
    (total : m+m'+d+d' = 3*(n+n') + 2) :
    2 ≤ l ∧ l ≤ 3 ∧ 2 ≤ l' ∧ l' ≤ 3 := by
  sorry

end NineBoundary





/- Q24, §§3 and 6: exact determinant identities and composite-modulus
   propagation, universally over integer vectors and finite chains.
   Primitive means that a Bezout witness for the two coordinates exists. -/
namespace NineBoundaryChain

abbrev Vec := ℤ × ℤ

def det (u v : Vec) : ℤ := u.1*v.2-u.2*v.1

def Primitive (u : Vec) : Prop :=
  ∃ a b : ℤ, a*u.1+b*u.2=1

theorem primitive_of_gcd_one (u : Vec) (hg : Int.gcd u.1 u.2 = 1) :
    Primitive u := by
  sorry

theorem junction_identity (u e f : Vec) :
    u.1 * det e f = e.1 * det u f - f.1 * det u e := by
  sorry

theorem junction_identity_y (u e f : Vec) :
    u.2 * det e f = e.2 * det u f - f.2 * det u e := by
  unfold det
  ring

/-- The equal-height determinant is divisible by the height; no prime
    modulus assumption and no sign restriction. -/
theorem equal_height_dvd (u e f : Vec) (r : ℤ)
    (hu : Primitive u) (he : det u e = r) (hf : det u f = r) :
    r ∣ det e f := by
  sorry

/-- Divisibility propagates through a primitive intermediate vector.
    This replaces a modular unit argument by an integer Bezout identity. -/
theorem dvd_trans_primitive (u v w : Vec) (r : ℤ)
    (hv : Primitive v) (huv : r ∣ det u v) (hvw : r ∣ det v w) :
    r ∣ det u w := by
  sorry

/-- Consecutive divisibility gives all ordered pairs throughout an
    arbitrary finite primitive chain indexed 0,...,N. -/
theorem all_pairs_dvd (r : ℤ) (N : ℕ) (e : ℕ → Vec)
    (prim : ∀ i ≤ N, Primitive (e i))
    (adj : ∀ i < N, r ∣ det (e i) (e (i+1))) :
    ∀ i j : ℕ, i ≤ j → j ≤ N → r ∣ det (e i) (e j) := by
  sorry

/-- Every ordered pair of directions in an equal-height chain has
    determinant divisible by r, given all primitive directions and
    primitive junctions of height r. -/
theorem equal_height_chain_dvd (r : ℤ) (N : ℕ) (e u : ℕ → Vec)
    (prim : ∀ i ≤ N, Primitive (e i))
    (joint : ∀ i < N, Primitive (u i))
    (left : ∀ i < N, det (u i) (e i) = r)
    (right : ∀ i < N, det (u i) (e (i+1)) = r) :
    ∀ i j : ℕ, i ≤ j → j ≤ N → r ∣ det (e i) (e j) := by
  sorry

/-- The paper's determinant lower bound under positive ordering. -/
theorem positive_pair_ge_height (r : ℤ) (N : ℕ) (e u : ℕ → Vec)
    (hr : 0 < r)
    (prim : ∀ i ≤ N, Primitive (e i))
    (joint : ∀ i < N, Primitive (u i))
    (left : ∀ i < N, det (u i) (e i) = r)
    (right : ∀ i < N, det (u i) (e (i+1)) = r)
    (pos : ∀ i j : ℕ, i < j → j ≤ N → 0 < det (e i) (e j)) :
    ∀ i j : ℕ, i < j → j ≤ N → r ≤ det (e i) (e j) := by
  sorry

end NineBoundaryChain
