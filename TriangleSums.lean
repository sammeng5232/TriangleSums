import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer right triangles with equal area plus perimeter

All side lengths and counting cutoffs are natural numbers.  Multiplying the area
condition by two avoids division.  The parameter of the paper is h = n + 3.
-/

namespace TriangleSums

/-- A positive integer right triangle with area plus perimeter A. -/
def Right (A a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 = c^2 ∧
    a*b + 2*(a+b+c) = 2*A

/-- Two solutions, with the interchange of the legs excluded. -/
def Shared (A : ℕ) : Prop :=
  ∃ a b c u v w : ℕ, Right A a b c ∧ Right A u v w ∧
    ¬ ((a = u ∧ b = v ∧ c = w) ∨ (a = v ∧ b = u ∧ c = w))

/-- Number of distinct values up to X represented at least twice. -/
noncomputable def count (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range (X+1)).filter Shared).card

/-- The factorization x y = 2 r² gives a triangle of inradius r. -/
theorem makeRight {r x y : ℕ} (hr : 0 < r) (h : x*y = 2*r^2) :
    Right ((r+2)*(3*r+x+y)) (2*r+x) (2*r+y) (2*r+x+y) := by
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_⟩
  · nlinarith only [h]
  · nlinarith only [h]

/-- Four times the proposed value at h = n + 3. -/
def poly (n : ℕ) := 3*(n+2)*(n+3)*(n+4)*(3*n+7)*(3*n+8)
def value (n : ℕ) := poly n / 4

/-- The first two factorizations, with denominators cleared. -/
private theorem pair_data (n : ℕ) (hn : n % 4 ≠ 3) :
    ∃ r x y t u v : ℕ,
      2*r = (n+4)*(3*n+5) ∧ x = n+4 ∧ 2*y = (n+4)*(3*n+5)^2 ∧
      t = (n+3)*(3*n+4) ∧ u = 8*(n+3) ∧ 4*v = (n+3)*(3*n+4)^2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2*k ∨ n = 4*k+1 := by
    by_cases he : n % 2 = 0
    · exact ⟨n/2, Or.inl (by omega)⟩
    · exact ⟨n/4, Or.inr (by omega)⟩
  rcases hk with rfl | rfl
  · refine ⟨(k+2)*(6*k+5), 2*k+4, (k+2)*(6*k+5)^2,
      (2*k+3)*(6*k+4), 8*(2*k+3), (2*k+3)*(3*k+2)^2, ?_⟩
    repeat' apply And.intro
    all_goals ring
  · refine ⟨(4*k+5)*(6*k+4), 4*k+5, 2*(4*k+5)*(6*k+4)^2,
      (4*k+4)*(12*k+7), 8*(4*k+4), (k+1)*(12*k+7)^2, ?_⟩
    repeat' apply And.intro
    all_goals ring

/-- The equation on the sides fixes the inradius. -/
def AtRadius (A r : ℕ) : Prop :=
  ∃ a b c : ℕ, Right A a b c ∧ a+b = 2*r+c

private theorem pair_full (n : ℕ) (hn : n % 4 ≠ 3) :
    4 * value n = poly n ∧ Shared (value n) ∧
    ∃ r t : ℕ, r < t ∧ t = (n+3)*(3*n+4) ∧ AtRadius (value n) r ∧ AtRadius (value n) t := by
  obtain ⟨r, x, y, t, u, v, hr, hx, hy, ht, hu, hv⟩ := pair_data n hn
  have hxy : x*y = 2*r^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [hx, show 2*((n+4)*y) = (n+4)*(2*y) by ring, hy,
        show 2*(2*r^2) = (2*r)^2 by ring, hr]
    ring
  have huv : u*v = 2*t^2 := by
    rw [hu, ht, show 8*(n+3)*v = 2*(n+3)*(4*v) by ring, hv]
    ring
  have h₁ : 4*((r+2)*(3*r+x+y)) = poly n := by
    rw [show 4*((r+2)*(3*r+x+y)) = (2*r+4)*(3*(2*r)+2*x+2*y) by ring,
      hr, hx, hy]
    unfold poly
    ring
  have h₂ : 4*((t+2)*(3*t+u+v)) = poly n := by
    rw [show 4*((t+2)*(3*t+u+v)) = (t+2)*(12*t+4*u+4*v) by ring, ht, hu, hv]
    unfold poly
    ring
  have ha : 4 * value n = poly n := by unfold value; omega
  have hp : 0 < r := by
    have : 0 < (n+4)*(3*n+5) := by positivity
    omega
  have hlt : r < t := by
    have : 2*t = 2*r + (3*n^2 + 9*n + 4) := by rw [hr, ht]; ring
    omega
  have p := makeRight hp hxy
  have q := makeRight (hp.trans hlt) huv
  rw [show (r+2)*(3*r+x+y) = value n by omega] at p
  rw [show (t+2)*(3*t+u+v) = value n by omega] at q
  exact ⟨ha, ⟨_,_,_,_,_,_,p,q,by omega⟩, r,t,hlt,ht,
    ⟨_,_,_,p,by omega⟩, ⟨_,_,_,q,by omega⟩⟩

/-- Every allowed parameter gives two inequivalent triangles. -/
theorem pair (n : ℕ) (hn : n % 4 ≠ 3) :
    4 * value n = poly n ∧ Shared (value n) := by
  obtain ⟨h₁,h₂,_⟩ := pair_full n hn
  exact ⟨h₁,h₂⟩

/-- Enumerate the parameters h = 3, 4, 5, 7, 8, 9, ... by their offset h - 3. -/
def offset (i : ℕ) := i + i / 3

theorem allowed (i : ℕ) : offset i % 4 ≠ 3 := by unfold offset; omega

theorem value_strict : StrictMono (fun i => value (offset i)) := by
  intro i j hij
  have h : offset i < offset j := by unfold offset; omega
  have hp : poly (offset i) < poly (offset j) := by
    unfold poly
    gcongr
  have hi := (pair _ (allowed i)).1
  have hj := (pair _ (allowed j)).1
  change value (offset i) < value (offset j)
  omega

theorem value_bound (n : ℕ) (hn : n % 4 ≠ 3) :
    4 * value n < 27 * (n+3)^5 := by
  rw [(pair _ hn).1]
  unfold poly
  have he : 27*(n+3)^5 = 3*(n+2)*(n+3)*(n+4)*(3*n+7)*(3*n+8) +
      (27*n^4 + 345*n^3 + 1620*n^2 + 3327*n + 2529) := by ring
  rw [he]
  exact Nat.lt_add_of_pos_right (by positivity)

/-- Main counting bound. The first 3*N indices have h ≤ 4*N + 1. -/
theorem many (N X : ℕ) (hX : 27*(4*N+1)^5 ≤ 4*X) :
    3*N ≤ count X := by
  classical
  let f := fun i => value (offset i)
  have sub : (Finset.range (3*N)).image f ⊆ (Finset.range (X+1)).filter Shared := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have h := Finset.mem_range.mp hi
    have hl : offset i + 3 ≤ 4*N+1 := by unfold offset; omega
    have hb : 4 * value (offset i) < 4*X :=
      (value_bound _ (allowed i)).trans_le (le_trans (by gcongr) hX)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold f; omega),
      (pair _ (allowed i)).2⟩
  have hs := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ value_strict.injective, Finset.card_range] at hs
  exact hs

/-- The third choice of inradius suggested by the two largest linear factors. -/
def radius (n : ℕ) := 9*(n+3)*(n+2)

/-- Existence of the factorization with this specific inradius. -/
def Extra (n : ℕ) : Prop :=
  ∃ x y : ℕ, x*y = 2*(radius n)^2 ∧
    (radius n + 2)*(3*radius n + x + y) = value n

def Eight (h : ℕ) : Prop :=
  h = 69 ∨ h = 71 ∨ h = 76 ∨ h = 79 ∨ h = 89 ∨ h = 111 ∨ h = 181 ∨ h = 324

/-- A difference of two squares leaves only a short list of divisors. -/
private theorem diff_squares (n k v : ℕ) (hn : n % 4 ≠ 3)
    (hk : n+3 = k+35) (hv : v^2 + 1152 = k^2) : Eight (n+3) := by
  have hle : v ≤ k := by nlinarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  have he : j * (2*v+j) = 1152 := by rw [hj] at hv; nlinarith
  have hj' : j < 34 := by
    by_contra! h
    have ht : 34*34 ≤ j*(2*v+j) := Nat.mul_le_mul h (by omega)
    omega
  have test : ∀ i : Fin 34, 1152 % i.val = 0 →
      i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 6 ∨
      i.val = 8 ∨ i.val = 9 ∨ i.val = 12 ∨ i.val = 16 ∨ i.val = 18 ∨
      i.val = 24 ∨ i.val = 32 := by decide
  have ht := test ⟨j,hj'⟩ (Nat.dvd_iff_mod_eq_zero.mp ⟨_,he.symm⟩)
  change j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨
    j = 12 ∨ j = 16 ∨ j = 18 ∨ j = 24 ∨ j = 32 at ht
  unfold Eight
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem necessary (n : ℕ) (hn : n % 4 ≠ 3) (h : Extra n) : Eight (n+3) := by
  obtain ⟨x,y,hxy,he⟩ := h
  let r := radius n
  have hr : 0 < r := by unfold r radius; positivity
  have hs : 35*r + 12*(x+y) = (n+3)*r := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < r+2 by positivity)
    have hp := (pair _ hn).1
    rw [← he] at hp
    unfold r radius
    unfold radius poly at hp
    linear_combination 3 * hp
  have hn' := Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) hs.le) hr
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn'
  have hsum : 12*(x+y) = r*k := by rw [hk, add_mul, mul_comm k] at hs; omega
  obtain ⟨w,hw⟩ : ∃ w : ℕ, y = x+w ∨ x = y+w := by
    rcases le_total x y with hxy' | hyx'
    · exact ⟨y-x, Or.inl (by omega)⟩
    · exact ⟨x-y, Or.inr (by omega)⟩
  change x*y = 2*r^2 at hxy
  have he' : (12*w)^2 + r^2*1152 = r^2*k^2 := by
    rw [← mul_pow, ← hsum]
    rcases hw with hw | hw <;> rw [hw] at hxy ⊢ <;> nlinarith only [hxy]
  have hd : r ∣ 12*w := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (r^2) 1152)).mpr
    rw [he']
    exact Nat.dvd_mul_right _ _
  obtain ⟨v,hv⟩ := hd
  apply diff_squares n k v hn (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < r^2 by positivity)
  rw [hv, mul_pow] at he'
  rw [mul_add]
  exact he'

/-- Exact classification for this additional choice of r, over the full range. -/
theorem extra_iff (n : ℕ) (hn : n % 4 ≠ 3) : Extra n ↔ Eight (n+3) := by
  refine ⟨necessary n hn, ?_⟩
  intro h
  unfold Eight at h
  have ht : n = 66 ∨ n = 68 ∨ n = 73 ∨ n = 76 ∨ n = 86 ∨ n = 108 ∨ n = 178 ∨
      n = 321 := by omega
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨56304, 63342, by decide⟩
  · exact ⟨44730, 89460, by decide⟩
  · exact ⟨38475, 136800, by decide⟩
  · exact ⟨36972, 166374, by decide⟩
  · exact ⟨35244, 281952, by decide⟩
  · exact ⟨36630, 659340, by decide⟩
  · exact ⟨48870, 3518640, by decide⟩
  · exact ⟨78489, 22604832, by decide⟩


theorem atRadius_iff {A r : ℕ} (hr : 0 < r) :
    AtRadius A r ↔ ∃ x y : ℕ, x*y = 2*r^2 ∧ (r+2)*(3*r+x+y) = A := by
  constructor
  · rintro ⟨a,b,c,⟨_,_,_,hp,hA⟩,he⟩
    have hac : a ≤ c := by nlinarith
    have hbc : b ≤ c := by nlinarith
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2*r ≤ a by omega)
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 2*r ≤ b by omega)
    have hc : c = 2*r+x+y := by omega
    rw [hx,hy,hc] at hp hA
    have hxy : x*y = 2*r^2 := by nlinarith only [hp]
    exact ⟨x,y,hxy,by nlinarith only [hxy,hA]⟩
  · rintro ⟨x,y,hxy,rfl⟩
    exact ⟨_,_,_,makeRight hr hxy,by omega⟩

/-- Exactly eight admissible parameters give a triangle of the specified radius. -/
theorem third_radius (n : ℕ) (hn : n % 4 ≠ 3) :
    AtRadius (value n) (radius n) ↔ Eight (n+3) :=
  (atRadius_iff (by unfold radius; positivity : 0 < radius n)).trans (extra_iff n hn)

/-- In each of the eight cases the three radii are strictly increasing. -/
theorem three (n : ℕ) (hn : n % 4 ≠ 3) (he : Eight (n+3)) :
    ∃ r t : ℕ, r < t ∧ t < radius n ∧
      AtRadius (value n) r ∧ AtRadius (value n) t ∧ AtRadius (value n) (radius n) := by
  obtain ⟨_,_,r,t,hlt,ht,hr,ht'⟩ := pair_full n hn
  refine ⟨r,t,hlt,?_,hr,ht',(third_radius n hn).mpr he⟩
  rw [ht]
  unfold radius
  nlinarith

end TriangleSums

namespace TriangleSums

/-- The monic quintic with z = 3h. Its value is 36 times area plus perimeter. -/
def quintic (z : ℚ) := (z+3)*z*(z-1)*(z-2)*(z-3)

private theorem roots (z : ℚ) (hz : quintic z = 0) :
    z = -3 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  simp only [quintic, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with (((h|h)|h)|h)|h
  · left; linarith
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/- Extract the two highest coefficients by taking finite differences. -/
set_option maxHeartbeats 1800000 in
private theorem top_coeffs (a b c K q : ℚ)
    (H : ∀ z : ℚ, quintic z =
      K*(z-a)*(z-b)*(z-c)*((z-a)*(z-(2*b-c))+q)) :
    K = 1 ∧ 2*a + 3*b = 3 := by
  have h₁ := H (-2)
  have h₂ := H (-1)
  have h₃ := H 0
  have h₄ := H 1
  have h₅ := H 2
  have h₆ := H 3
  unfold quintic at *
  have he : K = 1 := by
    linear_combination (h₁ - 5*h₂ + 10*h₃ - 10*h₄ + 5*h₅ - h₆) / 120
  refine ⟨he, ?_⟩
  subst K
  linear_combination (h₁ - 4*h₂ + 6*h₃ - 4*h₄ + h₅) / 24

private theorem identify (a b c p : ℚ) (hp : 0 < p)
    (hp' : 36*p^2 = b-c)
    (H : ∀ z : ℚ, quintic z =
      (z-a)*(z-b)*(z-c)*((z-a)*(z-(2*b-c))+2/p))
    (hs : 2*a + 3*b = 3) :
    (a = -3 ∧ b = 3 ∧ c = 2 ∧ p = 1/6) ∨
    (a = 0 ∧ b = 1 ∧ c = -3 ∧ p = 1/3) := by
  have ha := roots a (by rw [H a]; ring)
  have hb := roots b (by rw [H b]; ring)
  have hc := roots c (by rw [H c]; ring)
  have hd : (a = -3 ∧ b = 3) ∨ (a = 0 ∧ b = 1) := by
    rcases ha with h|h|h|h|h <;> rcases hb with g|g|g|g|g <;>
      subst a <;> subst b <;> norm_num at hs <;> norm_num
  have h4 := H 4
  unfold quintic at h4
  field_simp at h4
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hc with rfl|rfl|rfl|rfl|rfl <;>
    norm_num at h4 hp' ⊢ <;> nlinarith

/- Classify the normalized identity, where x = m(z-a) and r = p(z-a)(z-d). -/
set_option maxHeartbeats 1200000 in
private theorem classify (a d m p : ℚ) (hm : 0 < m) (hp : 0 < p)
    (H : ∀ z : ℚ, quintic z =
      36*(p*(z-a)*(z-d)+2)*(3*(p*(z-a)*(z-d)) + m*(z-a)
        + 2*(m*(z-a))*(p/m*(z-d))^2)) :
    (a = -3 ∧ d = 4 ∧ m = 1/3 ∧ p = 1/6) ∨
    (a = 0 ∧ d = 5 ∧ m = 8/3 ∧ p = 1/3) := by
  let b := d - m/(2*p)
  let c := d - m/p
  let K := 72*p^3/m
  have he : ∀ z : ℚ, quintic z =
      K*(z-a)*(z-b)*(z-c)*((z-a)*(z-(2*b-c))+2/p) := by
    intro z
    rw [H]
    unfold K b c
    field_simp
    ring
  obtain ⟨hk, hs⟩ := top_coeffs a b c K (2/p) he
  rw [hk] at he
  simp only [one_mul] at he
  have hm' : 72*p^3 = m := by
    exact (div_eq_one_iff_eq hm.ne').mp hk
  have hg : 36*p^2 = b-c := by
    unfold b c
    field_simp
    linarith only [hm']
  have hd : d = 2*b-c := by
    unfold b c
    field_simp
    ring
  rcases identify a b c p hp hg he hs with ⟨ha,hb,hc,hp'⟩ | ⟨ha,hb,hc,hp'⟩
  · left
    rw [hb,hc] at hd
    rw [hp'] at hm'
    exact ⟨ha, by linarith only [hd], by linarith only [hm'], hp'⟩
  · right
    rw [hb,hc] at hd
    rw [hp'] at hm'
    exact ⟨ha, by linarith only [hd], by linarith only [hm'], hp'⟩

open Polynomial

/-- The polynomial z ↦ 36 A(z/3). -/
noncomputable def target : ℚ[X] := (X+C 3)*X*(X-C 1)*(X-C 2)*(X-C 3)

private theorem deg_target : target.natDegree = 5 := by
  have step (P Q : ℚ[X]) (n : ℕ) (h : P.natDegree = n+1) (k : Q.natDegree = 1) :
      (P*Q).natDegree = n+1+1 := by
    have hP : P ≠ 0 := by intro he; rw [he, natDegree_zero] at h; omega
    have hQ : Q ≠ 0 := by intro he; rw [he, natDegree_zero] at k; omega
    rw [natDegree_mul hP hQ, h, k]
  unfold target
  refine step _ _ 3 (step _ _ 2 (step _ _ 1 (step _ _ 0 ?_ ?_) ?_) ?_) ?_
  all_goals simp only [natDegree_X_add_C, natDegree_X_sub_C, natDegree_X]

private theorem degree_sum {P Q : ℚ[X]} (hp : 0 < P.leadingCoeff)
    (hq : 0 < Q.leadingCoeff) (h : Q.natDegree ≤ P.natDegree) :
    (P+Q).natDegree = P.natDegree ∧ P+Q ≠ 0 := by
  have hpos : 0 < (P+Q).coeff P.natDegree := by
    rw [coeff_add, coeff_natDegree]
    rcases h.eq_or_lt with he | hl
    · rw [← he, coeff_natDegree]
      exact add_pos hp hq
    · rw [coeff_eq_zero_of_natDegree_lt hl, add_zero]
      exact hp
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_add_le _ _).trans (max_le le_rfl h)) hpos.ne', ?_⟩
  intro he
  rw [he, coeff_zero] at hpos
  exact lt_irrefl _ hpos

/-- With the factors ordered by degree, their degrees are forced. -/
private theorem degrees {r x y : ℚ[X]} (hr : 0 < r.leadingCoeff)
    (hx : 0 < x.leadingCoeff) (hy : 0 < y.leadingCoeff)
    (hxy : x*y = C 2*r^2)
    (ha : target = C 36*(r+C 2)*(C 3*r+x+y))
    (hord : x.natDegree ≤ y.natDegree) :
    r.natDegree = 2 ∧ x.natDegree = 1 ∧ y.natDegree = 3 := by
  have hr0 := leadingCoeff_ne_zero.mp hr.ne'
  have hx0 := leadingCoeff_ne_zero.mp hx.ne'
  have hy0 := leadingCoeff_ne_zero.mp hy.ne'
  have hdeg := congrArg natDegree hxy
  rw [natDegree_mul hx0 hy0, natDegree_C_mul (by norm_num : (2:ℚ) ≠ 0), natDegree_pow] at hdeg
  have hxr : x.natDegree ≤ r.natDegree := by omega
  have h2 : 0 < (C 2 : ℚ[X]).leadingCoeff := by rw [leadingCoeff_C]; norm_num
  obtain ⟨h₁, hn₁⟩ := degree_sum hr h2 (by rw [natDegree_C]; omega)
  obtain ⟨h₂, hn₂⟩ := degree_sum hr hx hxr
  have hd : (C 2*r).natDegree = r.natDegree := natDegree_C_mul (by norm_num)
  obtain ⟨h₃, hn₃⟩ := degree_sum (P := C 2*r) (by rw [leadingCoeff_mul]; exact mul_pos h2 hr)
    hx (hd.symm ▸ hxr)
  have H : target*x = C 36*((r+C 2)*(r+x)*(C 2*r+x)) := by
    have h3 : (C 3 : ℚ[X]) = C 2 + 1 := by
      rw [show (3:ℚ) = 2+1 by norm_num, map_add, map_one]
    rw [ha, h3]
    linear_combination (C 36*(r+C 2)) * hxy
  have ht : target ≠ 0 := by
    intro he
    have ht' := deg_target
    rw [he,natDegree_zero] at ht'
    contradiction
  have hdeg' := congrArg natDegree H
  rw [natDegree_mul ht hx0, deg_target, natDegree_C_mul (by norm_num : (36:ℚ) ≠ 0),
    natDegree_mul (mul_ne_zero hn₁ hn₂) hn₃, natDegree_mul hn₁ hn₂, h₁, h₂, h₃, hd] at hdeg'
  omega

private theorem parametrize {r x y : ℚ[X]} (hr : 0 < r.leadingCoeff)
    (hx : 0 < x.leadingCoeff) (hxy : x*y = C 2*r^2)
    (dr : r.natDegree = 2) (dx : x.natDegree = 1) :
    ∃ a d m p : ℚ, 0 < m ∧ 0 < p ∧
      (∀ z : ℚ, r.eval z = p*(z-a)*(z-d)) ∧
      (∀ z : ℚ, x.eval z = m*(z-a)) ∧
      (∀ z : ℚ, y.eval z = 2*(m*(z-a))*(p/m*(z-d))^2) := by
  let m := x.coeff 1
  let p := r.coeff 2
  have hm : 0 < m := by unfold m; rw [← dx, coeff_natDegree]; exact hx
  have hp : 0 < p := by unfold p; rw [← dr, coeff_natDegree]; exact hr
  let a := -x.coeff 0 / m
  let d := -r.coeff 1 / p - a
  have hx' (z : ℚ) : x.eval z = m*(z-a) := by
    have hxz := congrArg (eval z) (eq_X_add_C_of_natDegree_le_one dx.le)
    simp only [eval_add, eval_mul, eval_C, eval_X] at hxz
    rw [hxz]
    change m*z + x.coeff 0 = _
    unfold a
    field_simp
    ring
  have hr' (z : ℚ) : r.eval z = p*z^2 + r.coeff 1*z + r.coeff 0 := by
    have hrz := congrArg (eval z) (as_sum_range_C_mul_X_pow' r (n := 3) (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_add, eval_mul,
      eval_pow, eval_C, eval_X, eval_zero] at hrz
    rw [hrz]
    unfold p
    ring
  have ha : r.eval a = 0 := by
    have hax := congrArg (eval a) hxy
    simp only [eval_mul, eval_pow, eval_C, hx', sub_self, mul_zero, zero_mul] at hax
    nlinarith only [hax]
  have hr'' (z : ℚ) : r.eval z = p*(z-a)*(z-d) := by
    rw [hr' a] at ha
    rw [hr' z]
    unfold d
    field_simp
    linear_combination ha
  let w : ℚ[X] := C (p/m)*(X-C d)
  have hw (z : ℚ) : w.eval z = p/m*(z-d) := by simp [w]
  have hw' : r = x*w := by
    let _ : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
    apply Polynomial.funext
    intro z
    rw [hr'', eval_mul, hx', hw]
    field_simp
  have hy : y = C 2*x*w^2 := by
    apply mul_left_cancel₀ (leadingCoeff_ne_zero.mp hx.ne')
    rw [hxy, hw']
    ring
  refine ⟨a, d, m, p, hm, hp, hr'', hx', ?_⟩
  intro z
  rw [hy, eval_mul, eval_mul, eval_C, eval_pow, hx', hw]

/-- The two rows in the paper, in the coordinate z = 3h. -/
def Listed (r x y : ℚ[X]) : Prop :=
  (∀ z : ℚ, r.eval z = (z+3)*(z-4)/6 ∧ x.eval z = (z+3)/3 ∧
       y.eval z = (z+3)*(z-4)^2/6) ∨
  (∀ z : ℚ, r.eval z = z*(z-5)/3 ∧ x.eval z = 8*z/3 ∧
       y.eval z = z*(z-5)^2/12)

private theorem rigidity_ordered {r x y : ℚ[X]} (hr : 0 < r.leadingCoeff)
    (hx : 0 < x.leadingCoeff) (hy : 0 < y.leadingCoeff)
    (hxy : x*y = C 2*r^2)
    (ha : target = C 36*(r+C 2)*(C 3*r+x+y))
    (hord : x.natDegree ≤ y.natDegree) :
    Listed r x y := by
  obtain ⟨dr, dx, _⟩ := degrees hr hx hy hxy ha hord
  obtain ⟨a,d,m,p,hm,hp,hr',hx',hy'⟩ := parametrize hr hx hxy dr dx
  have h := classify a d m p hm hp (by
    intro z
    have he := congrArg (eval z) ha
    simp only [target, eval_mul, eval_sub, eval_add, eval_X, eval_C, hr', hx', hy'] at he
    exact he)
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · left
    intro z
    rw [hr', hx', hy']
    exact ⟨by ring, by ring, by ring⟩
  · right
    intro z
    rw [hr', hx', hy']
    exact ⟨by ring, by ring, by ring⟩

/-- No third polynomial representation of this quintic with positive leading
coefficients, even over the rationals. Swapping x and y interchanges the legs. -/
theorem rigidity {r x y : ℚ[X]} (hr : 0 < r.leadingCoeff)
    (hx : 0 < x.leadingCoeff) (hy : 0 < y.leadingCoeff)
    (hxy : x*y = C 2*r^2)
    (ha : target = C 36*(r+C 2)*(C 3*r+x+y)) :
    Listed r x y ∨ Listed r y x := by
  rcases le_total x.natDegree y.natDegree with h|h
  · exact Or.inl (rigidity_ordered hr hx hy hxy ha h)
  · right
    apply rigidity_ordered hr hy hx _ _ h
    · rwa [mul_comm y x]
    · rwa [add_right_comm (C 3*r) y x]
private theorem listed_correct {r x y : ℚ[X]} (h : Listed r x y) :
    x*y = C 2*r^2 ∧ target = C 36*(r+C 2)*(C 3*r+x+y) := by
  let _ : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  constructor
  · apply Polynomial.funext
    intro z
    simp only [eval_mul, eval_pow, eval_C]
    rcases h with h|h <;> obtain ⟨hr,hx,hy⟩ := h z <;> rw [hr,hx,hy] <;> ring
  · apply Polynomial.funext
    intro z
    simp only [target, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    rcases h with h|h <;> obtain ⟨hr,hx,hy⟩ := h z <;> rw [hr,hx,hy] <;> ring

/-- Equivalence in both directions, with polynomial identities over ℚ. -/
theorem classification {r x y : ℚ[X]} (hr : 0 < r.leadingCoeff)
    (hx : 0 < x.leadingCoeff) (hy : 0 < y.leadingCoeff) :
    (x*y = C 2*r^2 ∧ target = C 36*(r+C 2)*(C 3*r+x+y)) ↔
      Listed r x y ∨ Listed r y x := by
  constructor
  · exact fun h => rigidity hr hx hy h.1 h.2
  · rintro (h|h)
    · exact listed_correct h
    · rw [mul_comm x y, add_right_comm (C 3*r) x y]
      exact listed_correct h

end TriangleSums
