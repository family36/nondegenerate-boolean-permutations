import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic

/-! Exact inner sum on finite decision trees. -/
noncomputable section
open scoped Classical

namespace Q0011.Inner

variable {V I X : Type}

abbrev Bits (A : Set V) := A → Bool

def paint {A : Set V} (b : V → Bool) (a : Bits A) (v : V) : Bool :=
  if h : v ∈ A then a ⟨v, h⟩ else b v

theorem paint_in {A : Set V} (b : V → Bool) (a : Bits A) {v : V} (h : v ∈ A) :
    paint b a v = a ⟨v, h⟩ := dite_eq_left h

theorem paint_out {A : Set V} (b : V → Bool) (a : Bits A) {v : V} (h : v ∉ A) :
    paint b a v = b v := dite_eq_right h

def cut {A B : Set V} (h : B ⊆ A) (a : Bits A) : Bits B := fun v => a ⟨v.1, h v.2⟩

/-- Splitting a bit vector on a disjoint three-way cover is reversible. -/
theorem cut_bijective {A M L R : Set V} (m : M ⊆ A) (l : L ⊆ A) (r : R ⊆ A)
    (cov : ∀ v ∈ A, v ∈ M ∨ v ∈ L ∨ v ∈ R)
    (lm : ∀ v ∈ L, v ∉ M) (rm : ∀ v ∈ R, v ∉ M) (rl : ∀ v ∈ R, v ∉ L) :
    Function.Bijective (fun a : Bits A => (cut m a, cut l a, cut r a)) := by
  constructor
  · intro a b e
    have hm := congrArg Prod.fst e
    have hl := congrArg (fun p => p.2.1) e
    have hr := congrArg (fun p => p.2.2) e
    funext v
    rcases cov v.1 v.2 with hv|hv|hv
    · exact congrFun hm ⟨v.1, hv⟩
    · exact congrFun hl ⟨v.1, hv⟩
    · exact congrFun hr ⟨v.1, hv⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun v => paint (paint (paint (fun _ => false) c) b) a v.1, ?_⟩
    apply Prod.ext
    · funext v
      exact paint_in _ a v.2
    · apply Prod.ext
      · funext v
        exact (paint_out _ a (lm _ v.2)).trans (paint_in _ b v.2)
      · funext v
        exact (paint_out _ a (rm _ v.2)).trans
          ((paint_out _ b (rl _ v.2)).trans (paint_in _ c v.2))

variable (key : I → X → V) (allow : X → (I → Bool) → Prop)


def used (S : Set X) : Set V := {v | ∃ x ∈ S, ∃ i, key i x = v}

def live (S : Set X) (D : Set V) := used key S \ D

def common (S T : Set X) (D : Set V) := live key S D ∩ live key T D

def good (S : Set X) (b : V → Bool) : Prop :=
  ∀ x ∈ S, allow x (fun i => b (key i x))

def one (P : Prop) : ℕ := if P then 1 else 0

def count [Fintype V] (S : Set X) (D : Set V) (b : V → Bool) : ℕ :=
  ∑ a : Bits (live key S D), one (good key allow S (paint b a))

theorem one_and (P Q : Prop) : one (P ∧ Q) = one P * one Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [one, hp, hq]

theorem used_union (S T : Set X) : used key (S ∪ T) = used key S ∪ used key T := by
  ext v
  constructor
  · rintro ⟨x, h|h, i, e⟩
    · exact Or.inl ⟨x, h, i, e⟩
    · exact Or.inr ⟨x, h, i, e⟩
  · rintro (⟨x, h, i, e⟩|⟨x, h, i, e⟩)
    · exact ⟨x, Or.inl h, i, e⟩
    · exact ⟨x, Or.inr h, i, e⟩

theorem good_union (S T : Set X) (b : V → Bool) :
    good key allow (S ∪ T) b ↔ good key allow S b ∧ good key allow T b := by
  constructor
  · exact fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨hs, ht⟩ x (hx|hx)
    · exact hs x hx
    · exact ht x hx

/-- Restricting the parent assignment to a child preserves every input test there. -/
theorem child_good {S X₀ : Set X} {D M : Set V}
    (s : S ⊆ X₀) (m : M ⊆ live key X₀ D)
    (l : live key S (D ∪ M) ⊆ live key X₀ D)
    (b : V → Bool) (a : Bits (live key X₀ D)) :
    good key allow S (paint b a) ↔
      good key allow S (paint (paint b (cut m a)) (cut l a)) := by
  have eq : ∀ x ∈ S, (fun i => paint b a (key i x)) =
      (fun i => paint (paint b (cut m a)) (cut l a) (key i x)) := by
    intro x hx
    funext i
    have hx' : key i x ∈ used key S := ⟨x, hx, i, rfl⟩
    have hx₀ : key i x ∈ used key X₀ := ⟨x, s hx, i, rfl⟩
    by_cases hm : key i x ∈ M
    · have hl : key i x ∉ live key S (D ∪ M) := fun h => h.2 (Or.inr hm)
      rw [paint_in _ a (m hm), paint_out _ _ hl, paint_in _ _ hm]
      rfl
    · by_cases hd : key i x ∈ D
      · have hl : key i x ∉ live key S (D ∪ M) := fun h => h.2 (Or.inl hd)
        have hu : key i x ∉ live key X₀ D := fun h => h.2 hd
        rw [paint_out _ _ hu, paint_out _ _ hl, paint_out _ _ hm]
      · have hl : key i x ∈ live key S (D ∪ M) :=
          ⟨hx', fun h => h.elim hd hm⟩
        rw [paint_in _ a ⟨hx₀, hd⟩, paint_in _ (cut l a) hl]
        rfl
  constructor
  · intro h x hx
    rw [← eq x hx]
    exact h x hx
  · intro h x hx
    rw [eq x hx]
    exact h x hx

/-- Fix precisely the currently free variables needed by both children. -/
theorem count_split [Fintype V] (S T : Set X) (D : Set V) (b : V → Bool) :
    count key allow (S ∪ T) D b =
      ∑ a : Bits (common key S T D),
        count key allow S (D ∪ common key S T D) (paint b a) *
        count key allow T (D ∪ common key S T D) (paint b a) := by
  let A := live key (S ∪ T) D
  let M := common key S T D
  let L := live key S (D ∪ M)
  let R := live key T (D ∪ M)
  have s : S ⊆ S ∪ T := fun _ h => Or.inl h
  have t : T ⊆ S ∪ T := fun _ h => Or.inr h
  have hu : A = (used key S ∪ used key T) \ D := by
    unfold A live
    rw [used_union]
  have m : M ⊆ A := by
    rw [hu]
    exact fun _ h => ⟨Or.inl h.1.1, h.1.2⟩
  have l : L ⊆ A := by
    rw [hu]
    exact fun _ h => ⟨Or.inl h.1, fun d => h.2 (Or.inl d)⟩
  have r : R ⊆ A := by
    rw [hu]
    exact fun _ h => ⟨Or.inr h.1, fun d => h.2 (Or.inl d)⟩
  have lm : ∀ v ∈ L, v ∉ M := fun _ h hv => h.2 (Or.inr hv)
  have rm : ∀ v ∈ R, v ∉ M := fun _ h hv => h.2 (Or.inr hv)
  have rl : ∀ v ∈ R, v ∉ L := by
    intro v hr hl
    exact rm v hr ⟨⟨hl.1, fun d => hl.2 (Or.inl d)⟩,
      ⟨hr.1, fun d => hr.2 (Or.inl d)⟩⟩
  have cover : ∀ v ∈ A, v ∈ M ∨ v ∈ L ∨ v ∈ R := by
    rw [hu]
    intro v hv
    by_cases h : v ∈ M
    · exact Or.inl h
    · have hd : v ∉ D ∪ M := fun p => p.elim hv.2 h
      exact Or.inr (hv.1.imp (fun a => ⟨a, hd⟩) (fun a => ⟨a, hd⟩))
  let cost (p : Bits M × Bits L × Bits R) : ℕ :=
    one (good key allow S (paint (paint b p.1) p.2.1)) *
    one (good key allow T (paint (paint b p.1) p.2.2))
  calc
    _ = ∑ p, cost p := by
      apply Fintype.sum_bijective _ (cut_bijective m l r cover lm rm rl)
      intro a
      rw [good_union, child_good key allow s m l, child_good key allow t m r, one_and]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      unfold count
      rw [Fintype.sum_mul_sum]


theorem sum_one_eq_card {Y : Type} [Fintype Y] (p : Y → Prop) :
    (∑ y, one (p y)) = Fintype.card { y // p y } := by
  rw [Fintype.card_subtype, Finset.card_filter]
  rfl

theorem count_card [Fintype V] (S : Set X) (D : Set V) (b : V → Bool) :
    count key allow S D b =
      Fintype.card {a : Bits (live key S D) // good key allow S (paint b a)} :=
  sum_one_eq_card _

/-- An output agrees with all inherited values at this point. -/
def fits (x : X) (D : Set V) (b : V → Bool) (y : I → Bool) : Prop :=
  ∀ i, key i x ∈ D → y i = b (key i x)

def readLeaf (x : X) (D : Set V) (b : V → Bool) (a : Bits (live key {x} D)) :
    {y // fits key x D b y} :=
  ⟨fun i => paint b a (key i x), fun _ hi => paint_out _ _ (fun h => h.2 hi)⟩

theorem leaf_witness (x : X) (D : Set V) (v : live key {x} D) :
    ∃ i, key i x = v.1 := by
  obtain ⟨z, hz, i, e⟩ := v.2.1
  rw [Set.mem_singleton_iff] at hz
  exact ⟨i, hz ▸ e⟩

theorem readLeaf_bijective (x : X) (hinj : Function.Injective (fun i => key i x))
    (D : Set V) (b : V → Bool) : Function.Bijective (readLeaf key x D b) := by
  constructor
  · intro a a' h
    funext v
    obtain ⟨i, e⟩ := leaf_witness key x D v
    have hi : paint b a (key i x) = paint b a' (key i x) :=
      congrFun (congrArg Subtype.val h) i
    rw [e, paint_in _ _ v.2, paint_in _ _ v.2] at hi
    exact hi
  · intro y
    let a : Bits (live key {x} D) := fun v =>
      y.1 (Classical.choose (leaf_witness key x D v))
    refine ⟨a, Subtype.ext ?_⟩
    funext i
    change paint b a (key i x) = y.1 i
    by_cases h : key i x ∈ D
    · exact (paint_out b a (fun hv => hv.2 h)).trans (y.2 i h).symm
    · have hv : key i x ∈ live key {x} D := ⟨⟨x, rfl, i, rfl⟩, h⟩
      rw [paint_in b a hv]
      exact congrArg y.1 (hinj (Classical.choose_spec (leaf_witness key x D ⟨_, hv⟩)))

/-- A leaf counts the allowed outputs matching every fixed coordinate. -/
def scan [Fintype I] (x : X) (D : Set V) (b : V → Bool) : ℕ :=
  Fintype.card {y // fits key x D b y ∧ allow x y}

theorem count_leaf [Fintype I] [Fintype V] (x : X)
    (hinj : Function.Injective (fun i => key i x)) (D : Set V) (b : V → Bool) :
    count key allow {x} D b = scan key allow x D b := by
  calc
    _ = ∑ y : {y // fits key x D b y}, one (allow x y.1) := by
      apply Fintype.sum_bijective _ (readLeaf_bijective key x hinj D b)
      intro a
      simp [good, readLeaf]
    _ = _ := by
      rw [sum_one_eq_card]
      exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fits key x D b) (allow x))

inductive Tree (X : Type)
  | tip (x : X)
  | join (s t : Tree X)

def Tree.region : Tree X → Set X
  | .tip x => {x}
  | .join s t => s.region ∪ t.region

/-- Structural recursion. Only common free variables branch above a leaf. -/
def evaluate [Fintype I] [Fintype V] : Tree X → Set V → (V → Bool) → ℕ
  | .tip x, D, b => scan key allow x D b
  | .join s t, D, b =>
    let M := common key s.region t.region D
    ∑ a : Bits M, evaluate s (D ∪ M) (paint b a) * evaluate t (D ∪ M) (paint b a)

/-- No balance or disjointness condition on the input regions is needed. -/
theorem evaluate_correct [Fintype I] [Fintype V]
    (hinj : ∀ x, Function.Injective (fun i => key i x))
    (tree : Tree X) (D : Set V) (b : V → Bool) :
    evaluate key allow tree D b = count key allow tree.region D b := by
  induction tree generalizing D b with
  | tip x => exact (count_leaf key allow x (hinj x) D b).symm
  | join s t ihs iht =>
    rw [evaluate, Tree.region, count_split]
    apply Finset.sum_congr rfl
    intro a _
    rw [ihs, iht]

theorem evaluate_root [Fintype I] [Fintype V]
    (hinj : ∀ x, Function.Injective (fun i => key i x))
    (tree : Tree X) (hall : tree.region = Set.univ) :
    evaluate key allow tree ∅ (fun _ => false) =
      Fintype.card {a : Bits (live key Set.univ ∅) //
        good key allow Set.univ (paint (fun _ => false) a)} := by
  rw [evaluate_correct key allow hinj, hall, count_card]


theorem key_active (i : I) (x : X) : key i x ∈ live key Set.univ ∅ :=
  ⟨⟨x, Set.mem_univ _, i, rfl⟩, by simp⟩

/-- In the root expression the base bits disappear. -/
theorem evaluate_all [Fintype I] [Fintype V]
    (hinj : ∀ x, Function.Injective (fun i => key i x))
    (tree : Tree X) (hall : tree.region = Set.univ) :
    evaluate key allow tree ∅ (fun _ => false) =
      Fintype.card {a : Bits (live key Set.univ ∅) //
        ∀ x, allow x (fun i => a ⟨key i x, key_active key i x⟩)} := by
  rw [evaluate_root key allow hinj tree hall]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  have h : ∀ x, (fun i => paint (fun _ => false) a (key i x)) =
      (fun i => a ⟨key i x, key_active key i x⟩) := by
    intro x
    funext i
    exact paint_in _ _ (key_active key i x)
  simp only [good, h, Set.mem_univ, forall_true_left]

section Cube
variable [DecidableEq I]

/-- Replace one coordinate. -/
def put (x : I → Bool) (j : I) (b : Bool) : I → Bool :=
  fun k => if k = j then b else x k

/-- Split in the listed order, with no a priori constraint on ordering. -/
def cube : List I → (I → Bool) → Tree (I → Bool)
  | [], x => .tip x
  | j :: K, x => .join (cube K (put x j false)) (cube K (put x j true))

theorem mem_cube (K : List I) (x z : I → Bool) :
    z ∈ (cube K x).region ↔ ∀ k, k ∉ K → z k = x k := by
  induction K generalizing x with
  | nil =>
    simp only [cube, Tree.region, Set.mem_singleton_iff, List.not_mem_nil, not_false_eq_true, forall_true_left]
    exact funext_iff
  | cons j K ih =>
    rw [cube, Tree.region, Set.mem_union, ih, ih]
    constructor
    · rintro (h|h) k hk
      all_goals
        have hkj : k ≠ j := fun e => hk (List.mem_cons.mpr (Or.inl e))
        have hk' : k ∉ K := fun e => hk (List.mem_cons.mpr (Or.inr e))
        simpa [put, hkj] using h k hk'
    · intro h
      have aux : ∀ k, k ∉ K → z k = put x j (z j) k := by
        intro k hk
        by_cases hkj : k = j
        · simp [put, hkj]
        · have h' : k ∉ j :: K := fun e => (List.mem_cons.mp e).elim hkj hk
          simpa [put, hkj] using h k h'
      cases hz : z j with
      | false => exact Or.inl (hz ▸ aux)
      | true => exact Or.inr (hz ▸ aux)

theorem cube_full (K : List I) (hK : ∀ i, i ∈ K) (x : I → Bool) :
    (cube K x).region = Set.univ := by
  ext z
  exact ⟨fun _ => Set.mem_univ _, fun _ => (mem_cube K x z).mpr
    fun i hi => (hi (hK i)).elim⟩

/-- A row index paired with its projected input. Ignored coordinates are padded by false. -/
def cell (E : Finset (I × I)) (i : I) (x : I → Bool) : I × (I → Bool) :=
  (i, fun j => if (i, j) ∈ E then false else x j)

theorem cell_inj (E : Finset (I × I)) (x : I → Bool) :
    Function.Injective (fun i => cell E i x) := fun _ _ e => congrArg Prod.fst e

theorem cell_put (E : Finset (I × I)) (i j : I) (h : (i, j) ∈ E)
    (z : I → Bool) (b : Bool) : cell E i (put z j b) = cell E i z := by
  refine Prod.ext ?_ ?_
  · rfl
  funext k
  by_cases hk : k = j
  · simp [cell, put, hk, h]
  · simp [cell, put, hk]

theorem put_mem_cube {x z : I → Bool} {K : List I} {j : I}
    (hz : z ∈ (cube (j :: K) x).region) (b : Bool) :
    put z j b ∈ (cube K (put x j b)).region := by
  rw [mem_cube] at hz ⊢
  intro k hk
  by_cases h : k = j
  · simp [put, h]
  · have hk' : k ∉ j :: K := fun e => (List.mem_cons.mp e).elim h hk
    simp [put, h, hz k hk']

theorem used_side {E : Finset (I × I)} {K : List I} {j : I} (hj : j ∉ K)
    {x : I → Bool} {v : I × (I → Bool)} {b : Bool}
    (h : v ∈ used (cell E) (cube K (put x j b)).region)
    (hn : (v.1, j) ∉ E) : v.2 j = b := by
  obtain ⟨z, hz, i, rfl⟩ := h
  change (i, j) ∉ E at hn
  have ez := (mem_cube _ _ _).mp hz j hj
  simpa [cell, hn, put] using ez

/-- At a new split, the common variables are exactly the free cells of rows
ignoring that axis. This also handles a row ignoring several axes at once. -/
theorem cube_common (E : Finset (I × I)) (K : List I) (j : I) (hj : j ∉ K)
    (x : I → Bool) (D : Set (I × (I → Bool))) (v : I × (I → Bool)) :
    v ∈ common (cell E) (cube K (put x j false)).region (cube K (put x j true)).region D ↔
      v ∈ live (cell E) (cube (j :: K) x).region D ∧ (v.1, j) ∈ E := by
  constructor
  · rintro ⟨h₀, h₁⟩
    constructor
    · refine ⟨?_, h₀.2⟩
      rw [cube, Tree.region, used_union]
      exact Or.inl h₀.1
    · by_contra hn
      exact Bool.false_ne_true ((used_side hj h₀.1 hn).symm.trans (used_side hj h₁.1 hn))
  · rintro ⟨⟨⟨z, hz, i, rfl⟩, hd⟩, hi⟩
    exact ⟨⟨⟨_, put_mem_cube hz false, i, cell_put E i j hi z false⟩, hd⟩,
      ⟨⟨_, put_mem_cube hz true, i, cell_put E i j hi z true⟩, hd⟩⟩

end Cube

#print axioms cut_bijective
#print axioms count_split
#print axioms count_leaf
#print axioms evaluate_correct
#print axioms evaluate_all
#print axioms cube_full
#print axioms cube_common

end Q0011.Inner
end
