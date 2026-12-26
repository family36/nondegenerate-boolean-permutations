import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring.Basic

/-! A schedule records one table length per depth.
The cost model expands both children once for each of the 2^q assignments. -/
namespace Q0011.Bound

open Finset

section Axes
variable {R A : Type*} [DecidableEq A]

def live (J : R → Finset A) (U : Finset R) : Finset R :=
  U.filter fun i => 0 < (J i).card

def hit (J : R → Finset A) (U : Finset R) (j : A) : Finset R :=
  U.filter fun i => j ∈ J i

def rest (J : R → Finset A) (U : Finset R) (j : A) : Finset R :=
  U.filter fun i => j ∉ J i

def q (J : R → Finset A) (K : Finset A) (U : Finset R) (j : A) : ℕ :=
  ∑ i ∈ hit J U j, 2 ^ (K.card - (J i).card)

lemma hit_live (J : R → Finset A) (U : Finset R) (j : A) :
    hit J (live J U) j = hit J U j := by
  ext i
  simp only [hit, live, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, card_pos.mpr ⟨j, h.2⟩⟩, h.2⟩⟩

lemma split_live (J : R → Finset A) (U : Finset R) (j : A) :
    (hit J U j).card + (live J (rest J U j)).card = (live J U).card := by
  have he : live J (rest J U j) = rest J (live J U) j := by
    ext i
    simp only [rest, live, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [he, ← hit_live J U j]
  exact card_filter_add_card_filter_not (s := live J U) (fun i => j ∈ J i)

lemma row_bound {s h : ℕ} (hs : 0 < s) (hsh : s ≤ h) :
    s * 2 ^ (h - s) ≤ 2 ^ (h - 1) := by
  have hs' : s ≤ 2 ^ (s - 1) := by
    have hl : s - 1 < 2 ^ (s - 1) := Nat.lt_pow_self (by decide)
    omega
  calc
    _ ≤ 2 ^ (s - 1) * 2 ^ (h - s) := Nat.mul_le_mul_right _ hs'
    _ = _ := by rw [← Nat.pow_add, show s - 1 + (h - s) = h - 1 by omega]

lemma axis_average {J : R → Finset A} {K : Finset A} {U : Finset R} {j : A}
    (hsub : ∀ i ∈ U, J i ⊆ K) (hmin : ∀ k ∈ K, q J K U j ≤ q J K U k) :
    K.card * q J K U j ≤ (live J U).card * 2 ^ (K.card - 1) := by
  calc
    _ = ∑ _k ∈ K, q J K U j := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ k ∈ K, q J K U k := sum_le_sum hmin
    _ = ∑ k ∈ K, ∑ i ∈ live J U,
          if k ∈ J i then 2 ^ (K.card - (J i).card) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        rw [q, ← hit_live J U k, hit, sum_filter]
    _ = ∑ i ∈ live J U, ∑ k ∈ K,
          if k ∈ J i then 2 ^ (K.card - (J i).card) else 0 := sum_comm
    _ ≤ ∑ _i ∈ live J U, 2 ^ (K.card - 1) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hiU, hiJ⟩ := mem_filter.mp hi
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i hiU),
            sum_const, Nat.nsmul_eq_mul]
        exact row_bound hiJ (card_le_card (hsub i hiU))
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

lemma axis_hit (J : R → Finset A) (K : Finset A) (U : Finset R) (j : A) :
    q J K U j ≤ (hit J U j).card * 2 ^ (K.card - 1) := by
  calc
    _ ≤ ∑ _i ∈ hit J U j, 2 ^ (K.card - 1) := by
        unfold q
        refine sum_le_sum fun i hi => ?_
        have h : 0 < (J i).card := card_pos.mpr ⟨j, (mem_filter.mp hi).2⟩
        exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

/-- All minimum-cost tie choices are allowed. -/
inductive Schedule (J : R → Finset A) : Finset A → Finset R → List ℕ → Prop
  | leaf (U) : Schedule J ∅ U []
  | step {K U j qs} (hj : j ∈ K) (hm : ∀ k ∈ K, q J K U j ≤ q J K U k)
      (tail : Schedule J (K.erase j) (rest J U j) qs) :
      Schedule J K U (q J K U j :: qs)

theorem schedule_exists (J : R → Finset A) (K : Finset A) (U : Finset R) :
    ∃ qs, Schedule J K U qs := by
  induction K using Finset.eraseInduction generalizing U with
  | _ K ih =>
    rcases K.eq_empty_or_nonempty with rfl | hn
    · exact ⟨[], .leaf U⟩
    obtain ⟨j, hj, hm⟩ := K.exists_min_image (q J K U) hn
    obtain ⟨qs, hqs⟩ := ih j hj (rest J U j)
    exact ⟨_, .step hj hm hqs⟩

end Axes

/-- H is the remaining height after one split, b = 2^H, c = b - 1.
Use nonnegative multipliers z = H*b - c, (H+1)*c and (H+1)*b. -/
lemma combine {H b c d r x t : ℕ} (hH : 0 < H) (hb : 0 < b) (hc : c ≤ b)
    (ha : (H + 1) * x ≤ (d + r) * b) (hd : x ≤ d * b) (ht : H * t ≤ r * c) :
    (H + 1) * (x + t) ≤ (d + r) * (b + c) := by
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (hc.trans (Nat.le_mul_of_pos_left b hH))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hH hb)
  calc
    _ = z * ((H + 1) * x) + (H + 1) * c * x + (H + 1) * b * (H * t) := by
      rw [show H * b * ((H + 1) * (x + t)) =
          H * b * ((H + 1) * x) + (H + 1) * b * (H * t) by ring1, hz]
      ring1
    _ ≤ z * ((d + r) * b) + (H + 1) * c * (d * b) + (H + 1) * b * (r * c) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ha)
        (Nat.mul_le_mul_left _ hd)) (Nat.mul_le_mul_left _ ht)
    _ = (c + z) * ((d + r) * b) + H * b * ((d + r) * c) := by ring1
    _ = _ := by rw [← hz]; ring1

lemma step_bound {H d r x t : ℕ}
    (hzero : H = 0 → t = 0)
    (ha : (H + 1) * x ≤ (d + r) * 2 ^ H) (hd : x ≤ d * 2 ^ H)
    (ht : H * t ≤ r * (2 ^ H - 1)) :
    (H + 1) * (x + t) ≤ (d + r) * (2 ^ (H + 1) - 1) := by
  by_cases hH : H = 0
  · have hz := hzero hH
    subst H
    simpa [hz] using ha
  have hb : 0 < 2 ^ H := Nat.pow_pos (by decide)
  rw [show 2 ^ (H + 1) - 1 = 2 ^ H + (2 ^ H - 1) by rw [Nat.pow_succ]; omega]
  exact combine (Nat.pos_of_ne_zero hH) hb (Nat.sub_le _ _) ha hd ht

section Path
variable {R A : Type*} [DecidableEq A]

/-- Inequality (8), with the positive denominator cleared. The empty schedule is included. -/
theorem path_bound {J : R → Finset A} {K : Finset A} {U : Finset R} {qs : List ℕ}
    (hs : Schedule J K U qs) (hsub : ∀ i ∈ U, J i ⊆ K) :
    qs.length = K.card ∧ K.card * qs.sum ≤ (live J U).card * (2 ^ K.card - 1) := by
  induction hs with
  | leaf => simp
  | @step K U j qs hj hm _ ih =>
    have hnext : ∀ i ∈ rest J U j, J i ⊆ K.erase j := by
      intro i hi k hk
      obtain ⟨hiU, hn⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun he => hn (he ▸ hk), hsub i hiU hk⟩
    obtain ⟨hlen, ht⟩ := ih hnext
    have ha := axis_average hsub hm
    have hd := axis_hit J K U j
    have hc := card_erase_add_one hj
    rw [← hc, Nat.add_sub_cancel, ← split_live J U j] at ha
    rw [← hc, Nat.add_sub_cancel] at hd
    rw [List.length_cons, hlen, List.sum_cons, ← hc, ← split_live J U j]
    refine ⟨rfl, step_bound ?_ ha hd ht⟩
    intro h0
    have hnil : qs = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
    simp [hnil]

end Path

section Deterministic
variable {R A : Type*} [LinearOrder A]

def best (J : R → Finset A) (K : Finset A) (U : Finset R) : Finset A :=
  K.filter fun j => ∀ k ∈ K, q J K U j ≤ q J K U k

lemma best_nonempty (J : R → Finset A) (K : Finset A) (U : Finset R)
    (h : K.Nonempty) : (best J K U).Nonempty := by
  obtain ⟨j, hj, hm⟩ := K.exists_min_image (q J K U) h
  exact ⟨j, mem_filter.mpr ⟨hj, hm⟩⟩

/-- Minimize q first and then the axis itself. -/
def leastAxis (J : R → Finset A) (K : Finset A) (U : Finset R)
    (h : K.Nonempty) : A := (best J K U).min' (best_nonempty J K U h)

theorem leastAxis_spec (J : R → Finset A) (K : Finset A) (U : Finset R)
    (h : K.Nonempty) :
    leastAxis J K U h ∈ K ∧ ∀ k ∈ K,
      q J K U (leastAxis J K U h) ≤ q J K U k ∧
      (q J K U (leastAxis J K U h) = q J K U k → leastAxis J K U h ≤ k) := by
  have hm : leastAxis J K U h ∈ best J K U :=
    (best J K U).min'_mem (best_nonempty J K U h)
  obtain ⟨hj, hmin⟩ := mem_filter.mp hm
  refine ⟨hj, fun k hk => ⟨hmin k hk, fun he => ?_⟩⟩
  have hk' : k ∈ best J K U :=
    mem_filter.mpr ⟨hk, fun l hl => he.ge.trans (hmin l hl)⟩
  exact (best J K U).min'_le k hk'

/-- The schedule depends on J, K and U alone. -/
def greedy (J : R → Finset A) (K : Finset A) (U : Finset R) : List ℕ :=
  if h : K.Nonempty then
    let j := leastAxis J K U h
    q J K U j :: greedy J (K.erase j) (rest J U j)
  else []
termination_by K.card
decreasing_by exact card_erase_lt_of_mem (leastAxis_spec J K U h).1

theorem greedy_schedule (J : R → Finset A) (K : Finset A) (U : Finset R) :
    Schedule J K U (greedy J K U) := by
  induction K using Finset.eraseInduction generalizing U with
  | _ K ih =>
    rw [greedy]
    rcases K.eq_empty_or_nonempty with rfl | hn
    · rw [dite_eq_right Finset.not_nonempty_empty]
      exact .leaf _
    rw [dite_eq_left hn]
    obtain ⟨hj, hm⟩ := leastAxis_spec J K U hn
    exact .step hj (fun k hk => (hm k hk).1) (ih _ hj _)

end Deterministic

/-- Number of calls and internal products in the fully expanded recursion. -/
def calls : List ℕ → ℕ
  | [] => 1
  | x :: xs => 1 + 2 ^ x * (2 * calls xs)

def products : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x * (1 + 2 * products xs)

theorem calls_products (qs : List ℕ) : calls qs = 2 * products qs + 1 := by
  induction qs with
  | nil => rfl
  | cons x xs ih => rw [calls, products, ih]; ring1

theorem calls_bound (qs : List ℕ) :
    calls qs ≤ (2 * 2 ^ qs.length - 1) * 2 ^ qs.sum := by
  induction qs with
  | nil => simp [calls]
  | cons x xs ih =>
    have hpos : 0 < 2 ^ xs.length := Nat.pow_pos (by decide)
    have he : 2 * 2 ^ (xs.length + 1) - 1 = 1 + 2 * (2 * 2 ^ xs.length - 1) := by
      rw [Nat.pow_succ]
      omega
    rw [calls, List.length_cons, List.sum_cons, he, Nat.pow_add]
    calc
      _ ≤ 2 ^ x * 2 ^ xs.sum + 2 ^ x * (2 * ((2 * 2 ^ xs.length - 1) * 2 ^ xs.sum)) :=
        Nat.add_le_add (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih))
      _ = _ := by ring1

abbrev Root (n : ℕ) := (Fin n → Finset (Fin n)) × Finset (Fin n → Bool)

theorem roots_card (n : ℕ) : Fintype.card (Root n) = 2 ^ (n ^ 2 + 2 ^ n) := by
  unfold Root
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
      Fintype.card_finset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.pow_add, Nat.pow_two, Nat.pow_mul]

theorem root_bound {n : ℕ} (hn : 0 < n) {p : Root n} {qs : List ℕ}
    (hs : Schedule p.1 univ univ qs) :
    qs.sum ≤ 2 ^ n - 1 ∧ calls qs ≤ (2 * 2 ^ n - 1) * 2 ^ (2 ^ n - 1) := by
  obtain ⟨hlen, hpath⟩ := path_bound hs (fun i _ => subset_univ (p.1 i))
  rw [card_univ, Fintype.card_fin] at hlen hpath
  have hm : (live p.1 univ).card ≤ n := card_finset_fin_le _
  have hq := Nat.le_of_mul_le_mul_left (hpath.trans (Nat.mul_le_mul_right _ hm)) hn
  have hc := calls_bound qs
  rw [hlen] at hc
  exact ⟨hq, hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq))⟩

/-- Count all roots including all prohibited output sets. A single schedule per root
is used at every branch. Repeated occurrences are counted in full. -/
theorem total_bound {n : ℕ} (hn : 0 < n) (f : Root n → List ℕ)
    (hf : ∀ p, Schedule p.1 univ univ (f p)) :
    (∑ p, calls (f p)) ≤ (2 * 2 ^ n - 1) * 2 ^ (n ^ 2 + 2 * 2 ^ n - 1) ∧
    2 * (∑ p, products (f p)) ≤ (2 * 2 ^ n - 1) * 2 ^ (n ^ 2 + 2 * 2 ^ n - 1) := by
  have h : (∑ p, calls (f p)) ≤ (2 * 2 ^ n - 1) * 2 ^ (n ^ 2 + 2 * 2 ^ n - 1) := by
    calc
      _ ≤ ∑ _p : Root n, (2 * 2 ^ n - 1) * 2 ^ (2 ^ n - 1) :=
        sum_le_sum fun p _ => (root_bound hn (p := p) (hf p)).2
      _ = _ := by
        have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
        rw [sum_const, Nat.nsmul_eq_mul, card_univ, roots_card,
          show n ^ 2 + 2 * 2 ^ n - 1 = (n ^ 2 + 2 ^ n) + (2 ^ n - 1) by omega,
          Nat.pow_add 2 (n ^ 2 + 2 ^ n)]
        ring1
  refine ⟨h, le_trans ?_ h⟩
  rw [Finset.mul_sum]
  exact sum_le_sum fun p _ => by rw [calls_products]; exact Nat.le_succ _

def rootSchedule {n : ℕ} (p : Root n) : List ℕ := greedy p.1 univ univ

theorem greedy_total_bound {n : ℕ} (hn : 0 < n) :
    (∑ p : Root n, calls (rootSchedule p)) ≤
      (2 * 2 ^ n - 1) * 2 ^ (n ^ 2 + 2 * 2 ^ n - 1) ∧
    2 * (∑ p : Root n, products (rootSchedule p)) ≤
      (2 * 2 ^ n - 1) * 2 ^ (n ^ 2 + 2 * 2 ^ n - 1) :=
  total_bound hn rootSchedule (fun p => greedy_schedule p.1 univ univ)

end Q0011.Bound

#print axioms Q0011.Bound.axis_average
#print axioms Q0011.Bound.axis_hit
#print axioms Q0011.Bound.schedule_exists
#print axioms Q0011.Bound.step_bound
#print axioms Q0011.Bound.path_bound
#print axioms Q0011.Bound.leastAxis_spec
#print axioms Q0011.Bound.greedy_schedule
#print axioms Q0011.Bound.calls_products
#print axioms Q0011.Bound.calls_bound
#print axioms Q0011.Bound.roots_card
#print axioms Q0011.Bound.root_bound
#print axioms Q0011.Bound.total_bound
#print axioms Q0011.Bound.greedy_total_bound
