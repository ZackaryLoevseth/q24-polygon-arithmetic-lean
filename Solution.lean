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
  have hr2 : 16*r ≤ r*r := Nat.mul_le_mul_right r hr
  have hx : 3*(r*r) ≤ 4*(r*U) := by
    have h := Nat.mul_le_mul_left r hu
    simpa only [Nat.mul_left_comm r 3, Nat.mul_left_comm r 4] using h
  apply Nat.lt_of_not_ge
  intro h
  have hgap : 31*r ≤ 8*(r*(U-L)) := by
    rw [Nat.mul_sub]
    omega
  have hdiff : 4 ≤ U-L := by
    apply Nat.le_of_not_lt
    intro hd
    have hsmall := Nat.mul_le_mul_left r (show U-L ≤ 3 by omega)
    rw [Nat.mul_comm r 3] at hsmall
    omega
  have harea := Nat.mul_le_mul_left (r*U) hdiff
  rw [Nat.mul_comm (r*U) 4] at harea
  omega

theorem finalContradiction (r s A B : Nat)
    (hs : 2 ≤ s) (hb : s ≤ B) (hr : 4*(B*s) ≤ r)
    (hlo : s*(r-s) ≤ A+B)
    (hhi : A ≤ s*s + (s-1)*r) : False := by
  have h1 := Nat.mul_le_mul_right s hb
  have h2 := Nat.mul_le_mul_left B hs
  rw [Nat.mul_comm B 2] at h2
  rw [Nat.mul_sub] at hlo
  rw [Nat.sub_mul, Nat.one_mul] at hhi
  have h3 := Nat.mul_le_mul_right r hs
  omega

theorem bothShortImpossible (r s X B : Nat)
    (hs : 2 ≤ s) (hs' : s ≤ 6) (hb : 2*s ≤ B)
    (hr : 4*B ≤ r) (hx : X = s*s) (hu : r ≤ X) : False := by
  have h := Nat.mul_le_mul_right s hs'
  omega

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
  have ⟨a,b⟩ := sideGap h
  have ⟨c,e⟩ := sideGap h'
  have f := b (by omega)
  have g := e (by omega)
  omega

end NineBoundary

#print axioms NineBoundary.longEdge
#print axioms NineBoundary.finalContradiction
#print axioms NineBoundary.bothShortImpossible

#print axioms NineBoundary.forceTwoSingleSides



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
  refine ⟨Int.gcdA u.1 u.2, Int.gcdB u.1 u.2, ?_⟩
  have h := Int.gcd_eq_gcd_ab u.1 u.2
  rw [hg] at h
  simpa [mul_comm] using h.symm

theorem junction_identity (u e f : Vec) :
    u.1 * det e f = e.1 * det u f - f.1 * det u e := by
  unfold det
  ring

theorem junction_identity_y (u e f : Vec) :
    u.2 * det e f = e.2 * det u f - f.2 * det u e := by
  unfold det
  ring

/-- The equal-height determinant is divisible by the height; no prime
    modulus assumption and no sign restriction. -/
theorem equal_height_dvd (u e f : Vec) (r : ℤ)
    (hu : Primitive u) (he : det u e = r) (hf : det u f = r) :
    r ∣ det e f := by
  obtain ⟨a,b,hab⟩ := hu
  have h1 := junction_identity u e f
  have h2 := junction_identity_y u e f
  rw [he,hf] at h1 h2
  refine ⟨a*(e.1-f.1)+b*(e.2-f.2),?_⟩
  calc
    det e f = (a*u.1+b*u.2)*det e f := by rw [hab,one_mul]
    _ = a*(u.1*det e f) + b*(u.2*det e f) := by ring
    _ = r*(a*(e.1-f.1)+b*(e.2-f.2)) := by rw [h1,h2]; ring

/-- Divisibility propagates through a primitive intermediate vector.
    This replaces a modular unit argument by an integer Bezout identity. -/
theorem dvd_trans_primitive (u v w : Vec) (r : ℤ)
    (hv : Primitive v) (huv : r ∣ det u v) (hvw : r ∣ det v w) :
    r ∣ det u w := by
  obtain ⟨a,b,hab⟩ := hv
  obtain ⟨m,hm⟩ := huv
  obtain ⟨n,hn⟩ := hvw
  have hx : v.1*det u w = u.1*det v w + w.1*det u v := by
    unfold det
    ring
  have hy : v.2*det u w = u.2*det v w + w.2*det u v := by
    unfold det
    ring
  refine ⟨a*(u.1*n+w.1*m)+b*(u.2*n+w.2*m),?_⟩
  calc
    det u w = (a*v.1+b*v.2)*det u w := by rw [hab,one_mul]
    _ = a*(v.1*det u w)+b*(v.2*det u w) := by ring
    _ = r*(a*(u.1*n+w.1*m)+b*(u.2*n+w.2*m)) := by rw [hx,hy,hm,hn]; ring

/-- Consecutive divisibility gives all ordered pairs throughout an
    arbitrary finite primitive chain indexed 0,...,N. -/
theorem all_pairs_dvd (r : ℤ) (N : ℕ) (e : ℕ → Vec)
    (prim : ∀ i ≤ N, Primitive (e i))
    (adj : ∀ i < N, r ∣ det (e i) (e (i+1))) :
    ∀ i j : ℕ, i ≤ j → j ≤ N → r ∣ det (e i) (e j) := by
  intro i j
  induction j generalizing i with
  | zero =>
    intro hij hj
    have h : i = 0 := by omega
    subst i
    simp [det, mul_comm]
  | succ j ih =>
    intro hij hj
    by_cases heq : i = j+1
    · subst i
      simp [det,mul_comm]
    · have hij' : i ≤ j := by omega
      exact dvd_trans_primitive (e i) (e j) (e (j+1)) r
        (prim j (by omega)) (ih i hij' (by omega)) (adj j (by omega))

/-- Every ordered pair of directions in an equal-height chain has
    determinant divisible by r, given all primitive directions and
    primitive junctions of height r. -/
theorem equal_height_chain_dvd (r : ℤ) (N : ℕ) (e u : ℕ → Vec)
    (prim : ∀ i ≤ N, Primitive (e i))
    (joint : ∀ i < N, Primitive (u i))
    (left : ∀ i < N, det (u i) (e i) = r)
    (right : ∀ i < N, det (u i) (e (i+1)) = r) :
    ∀ i j : ℕ, i ≤ j → j ≤ N → r ∣ det (e i) (e j) :=
  all_pairs_dvd r N e prim
    (fun i hi => equal_height_dvd (u i) (e i) (e (i+1)) r
      (joint i hi) (left i hi) (right i hi))

/-- The paper's determinant lower bound under positive ordering. -/
theorem positive_pair_ge_height (r : ℤ) (N : ℕ) (e u : ℕ → Vec)
    (hr : 0 < r)
    (prim : ∀ i ≤ N, Primitive (e i))
    (joint : ∀ i < N, Primitive (u i))
    (left : ∀ i < N, det (u i) (e i) = r)
    (right : ∀ i < N, det (u i) (e (i+1)) = r)
    (pos : ∀ i j : ℕ, i < j → j ≤ N → 0 < det (e i) (e j)) :
    ∀ i j : ℕ, i < j → j ≤ N → r ≤ det (e i) (e j) := by
  intro i j hij hj
  obtain ⟨k,hk⟩ := equal_height_chain_dvd r N e u prim joint left right i j (by omega) hj
  have hp := pos i j hij hj
  rw [hk] at hp ⊢
  have hkp : 0 < k := by
    by_contra hn
    have hnp : k ≤ 0 := by omega
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hnp)) hp
  nlinarith

#print axioms primitive_of_gcd_one
#print axioms junction_identity
#print axioms equal_height_dvd
#print axioms dvd_trans_primitive
#print axioms all_pairs_dvd
#print axioms equal_height_chain_dvd
#print axioms positive_pair_ge_height

end NineBoundaryChain
