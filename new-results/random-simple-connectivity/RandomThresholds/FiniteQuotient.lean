import RandomThresholds.SectionIncidence

/-! # Deterministic nonabelian majority-gauge estimates for flag quotients -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

variable {X Y Γ : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Γ]

/-- Frequency of a label in a finite row or column. -/
def labelFrequency (A : Finset X) (f : X → Γ) (g : Γ) : ℕ :=
  (A.filter fun x => f x = g).card

/-- Ordered disagreeing pairs of labels in a finite row or column. -/
def labelDisagreements (A : Finset X) (f : X → Γ) : Finset (X × X) :=
  (A.product A).filter fun xy => f xy.1 ≠ f xy.2

omit [DecidableEq X] in
theorem exists_majorityLabel [Nonempty Γ] (A : Finset X) (f : X → Γ) :
    ∃ g : Γ, ∀ h, labelFrequency A f h ≤ labelFrequency A f g := by
  by_cases he : A.Nonempty
  · obtain ⟨g,hg,hm⟩ := exists_max_image (A.image f) (labelFrequency A f) (he.image _)
    refine ⟨g,fun h => ?_⟩
    by_cases hh : h ∈ A.image f
    · exact hm h hh
    · have hzero : labelFrequency A f h = 0 := by
        unfold labelFrequency
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hh (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      omega
  · obtain ⟨g⟩ := ‹Nonempty Γ›
    exact ⟨g,by simp [labelFrequency,not_nonempty_iff_eq_empty.mp he]⟩

/-- The exact finite majority inequality, counting ordered pairs:
N times the number of deviations is bounded by the number of unequal
ordered label pairs. No group structure is needed here. -/
theorem majority_deviation_bound (A : Finset X) (f : X → Γ) (g : Γ)
    (hg : ∀ h, labelFrequency A f h ≤ labelFrequency A f g) :
    A.card*(A.card-labelFrequency A f g) ≤ (labelDisagreements A f).card := by
  have heq : (labelDisagreements A f).card =
      ∑ x ∈ A, (A.card-labelFrequency A f (f x)) := by
    unfold labelDisagreements
    rw [card_filter, product_eq_sprod, sum_product]
    apply sum_congr rfl
    intro x hx
    simp only [← card_filter]
    have h : (A.filter fun y => f x ≠ f y) = A \ (A.filter fun y => f y = f x) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_sdiff]; aesop
    change (A.filter fun y => f x ≠ f y).card = _
    rw [h,card_sdiff_of_subset (filter_subset _ _)]
    rfl
  rw [heq]
  calc
    _ = ∑ _x ∈ A, (A.card-labelFrequency A f g) := by simp
    _ ≤ _ := sum_le_sum (fun x _ => Nat.sub_le_sub_left (hg (f x)) _)

section Group

variable [Group Γ]

/-- Relative label of an oriented row pair observed in a common column. -/
def rowRelative (a : X → Y → Γ) (z w : X) (x : Y) : Γ :=
  a z x * (a w x)⁻¹

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Γ] in
theorem rowRelative_reverse (a : X → Y → Γ) (z w : X) (x : Y) :
    rowRelative a w z x = (rowRelative a z w x)⁻¹ := by
  unfold rowRelative
  group

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Γ] in
theorem rowRelative_triangle (a : X → Y → Γ) (z w t : X) (x : Y) :
    rowRelative a z w x * rowRelative a w t x = rowRelative a z t x := by
  unfold rowRelative
  group

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Γ] in
/-- Violation of a row pair equality is exactly violation of the matching
column pair equality, also in a nonabelian group. -/
theorem rectangle_consistency_iff (a : X → Y → Γ) (z w : X) (x y : Y) :
    rowRelative a z w x = rowRelative a z w y ↔
      (a z x)⁻¹*a z y = (a w x)⁻¹*a w y := by
  constructor
  · intro h
    have hh := congrArg (fun g => (a z x)⁻¹*g*a w y) h
    unfold rowRelative at hh
    calc
      (a z x)⁻¹*a z y = (a z x)⁻¹*(a z y*(a w y)⁻¹)*a w y := by group
      _ = (a z x)⁻¹*(a z x*(a w x)⁻¹)*a w y := hh.symm
      _ = _ := by group
  · intro h
    have hh := congrArg (fun g => a z x*g*(a w y)⁻¹) h
    unfold rowRelative
    calc
      a z x*(a w x)⁻¹ = a z x*((a w x)⁻¹*a w y)*(a w y)⁻¹ := by group
      _ = a z x*((a z x)⁻¹*a z y)*(a w y)⁻¹ := hh.symm
      _ = _ := by group

/-- A row-vertex gauge changes observed relative labels in the same way
as the complete row-graph cochain. -/
def gaugeCross (a : X → Y → Γ) (r : X → Γ) (c : Y → Γ) (z : X) (x : Y) : Γ :=
  (r z)⁻¹*a z x*c x

def gaugeRow (g : X → X → Γ) (r : X → Γ) (z w : X) : Γ :=
  (r z)⁻¹*g z w*r w

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Γ] in
theorem relative_gauge (a : X → Y → Γ) (r : X → Γ) (c : Y → Γ) (z w : X) (x : Y) :
    rowRelative (gaugeCross a r c) z w x = gaugeRow (fun u v => rowRelative a u v x) r z w := by
  unfold rowRelative gaugeCross gaugeRow
  group

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Γ] in
theorem relative_gauge_preserves_dev (a : X → Y → Γ) (g : X → X → Γ)
    (r : X → Γ) (c : Y → Γ) (z w : X) (x : Y) :
    rowRelative (gaugeCross a r c) z w x = gaugeRow g r z w ↔ rowRelative a z w x = g z w := by
  rw [relative_gauge]
  unfold gaugeRow
  simp only [mul_left_inj,mul_right_inj]


omit [DecidableEq X] [DecidableEq Γ] in
theorem root_gauge_iff (g : X → X → Γ) (r z w : X) :
    gaugeRow g (fun z => (g r z)⁻¹) z w = 1 ↔ g r z * g z w = g r w := by
  unfold gaugeRow
  rw [inv_inv]
  exact mul_inv_eq_one

/-- Failure of the complete row triangle relation. -/
def badRowTriangle (g : X → X → Γ) (a b c : X) : Prop :=
  g a b*g b c ≠ g a c

omit [DecidableEq X] [DecidableEq Γ] in
theorem bad_triangle_cone (g : X → X → Γ) (a b c v : X)
    (hbad : badRowTriangle g a b c) :
    badRowTriangle g a b v ∨ badRowTriangle g b c v ∨ badRowTriangle g a c v := by
  unfold badRowTriangle at *
  by_contra! hn
  rcases hn with ⟨h₁,h₂,h₃⟩
  apply hbad
  apply mul_right_cancel (b := g c v)
  rw [mul_assoc,h₂,h₁,h₃]

/-- Ordered bad triples in the complete row graph. -/
def badRowTriples (R : Finset X) (g : X → X → Γ) : Finset (X×X×X) :=
  (R.product (R.product R)).filter fun x => badRowTriangle g x.1 x.2.1 x.2.2

/-- A row triangle is witnessed by a common column. -/
def witnessedRowTriples (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (g : X → X → Γ) : Finset (X×X×X) :=
  (badRowTriples R g).filter fun x => ∃ y ∈ C, cross x.1 y ∧ cross x.2.1 y ∧ cross x.2.2 y

/-- Good fourth-row labels all of whose three cone triangles have a
common column (not necessarily the same column). -/
def coneRows (R : Finset X) (C : Finset Y) (cross : X → Y → Prop) (a b c : X) : Finset X :=
  R.filter fun v =>
    (∃ y ∈ C, cross a y ∧ cross b y ∧ cross v y) ∧
    (∃ y ∈ C, cross b y ∧ cross c y ∧ cross v y) ∧
    (∃ y ∈ C, cross a y ∧ cross c y ∧ cross v y)

omit [DecidableEq Y] [DecidableEq Γ] in
/-- Cone testing: if every bad complete row triangle has at least L
cone rows, then L times their count is bounded by 3|R| times the number
of bad witnessed row triangles. This counts oriented triples, so no
symmetry or distinctness convention is needed. -/
theorem cone_test_count (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (g : X → X → Γ) (L : ℕ)
    (hL : ∀ t ∈ badRowTriples R g, L ≤ (coneRows R C cross t.1 t.2.1 t.2.2).card) :
    L*(badRowTriples R g).card ≤ 3*R.card*(witnessedRowTriples R C cross g).card := by
  let F := (badRowTriples R g).sigma (fun t => coneRows R C cross t.1 t.2.1 t.2.2)
  let W := witnessedRowTriples R C cross g
  let H := (univ : Finset (Fin 3)).product (R.product W)
  let f : Sigma (fun _ : X×X×X => X) → Fin 3 × X × (X×X×X) := fun ⟨⟨a,b,c⟩,v⟩ =>
    if badRowTriangle g a b v then (0,c,a,b,v) else
      if badRowTriangle g b c v then (1,a,b,c,v) else (2,b,a,c,v)
  have hsub : F.image f ⊆ H := by
    intro t ht
    obtain ⟨⟨⟨a,b,c⟩,v⟩,hf,rfl⟩ := mem_image.mp ht
    obtain ⟨hbad,hv⟩ := mem_sigma.mp hf
    obtain ⟨hR,hbad⟩ := mem_filter.mp hbad
    obtain ⟨ha,hbc⟩ := mem_product.mp hR
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    obtain ⟨hv,hcone⟩ := mem_filter.mp hv
    change (if badRowTriangle g a b v then (0,c,a,b,v) else
      if badRowTriangle g b c v then (1,a,b,c,v) else (2,b,a,c,v)) ∈ H
    split_ifs with h₁ h₂
    · exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hc,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hv⟩⟩,h₁⟩,hcone.1⟩⟩⟩
    · exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨ha,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_product.mpr ⟨hc,hv⟩⟩,h₂⟩,hcone.2.1⟩⟩⟩
    · have h₃ := (bad_triangle_cone g a b c v hbad).resolve_left h₁ |>.resolve_left h₂
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hb,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hc,hv⟩⟩,h₃⟩,hcone.2.2⟩⟩⟩
  let inv : Fin 3 × X × (X×X×X) → Sigma (fun _ : X×X×X => X) := fun ⟨j,x,a,b,v⟩ =>
    if j = 0 then ⟨(a,b,x),v⟩ else if j = 1 then ⟨(x,a,b),v⟩ else ⟨(a,x,b),v⟩
  have hinv : ∀ x, inv (f x) = x := by
    rintro ⟨⟨a,b,c⟩,v⟩
    dsimp [f,inv]
    split_ifs <;> simp_all
  have hin : Set.InjOn f ↑F := fun a _ b _ h => by rw [← hinv a,← hinv b,h]
  have hcount := card_le_card hsub
  rw [card_image_of_injOn hin] at hcount
  have hh : H.card = 3*R.card*W.card := by
    simp [H,product_eq_sprod,card_product,mul_assoc]
  rw [hh] at hcount
  have hlower : L*(badRowTriples R g).card ≤ F.card := by
    change _ ≤ ((badRowTriples R g).sigma fun t => coneRows R C cross t.1 t.2.1 t.2.2).card
    rw [card_sigma]
    calc
      _ = ∑ _t ∈ badRowTriples R g, L := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hL
  exact hlower.trans hcount

/-- Common columns of an ordered pair of rows. -/
def commonColumns (C : Finset Y) (cross : X → Y → Prop) (z w : X) : Finset Y :=
  C.filter fun x => cross z x ∧ cross w x

/-- Rows incident with a given column. -/
def columnRows (R : Finset X) (cross : X → Y → Prop) (x : Y) : Finset X :=
  R.filter fun z => cross z x

/-- Actual ordered deviations from the majority row-pair labels. -/
def rowDeviations (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) : Finset (X×X×Y) :=
  (R.product (R.product C)).filter
    (fun x => cross x.1 x.2.2 ∧ cross x.2.1 x.2.2 ∧ rowRelative a x.1 x.2.1 x.2.2 ≠ g x.1 x.2.1)

omit [DecidableEq X] [DecidableEq Y] in
theorem mem_rowDeviations (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) (z w : X) (x : Y) :
    (z,w,x) ∈ rowDeviations R C cross a g ↔
      z ∈ R ∧ w ∈ R ∧ x ∈ C ∧ cross z x ∧ cross w x ∧ rowRelative a z w x ≠ g z w := by
  simp [rowDeviations,Finset.mem_product,and_assoc]

omit [DecidableEq X] [DecidableEq Y] in
/-- A bad witnessed row triangle must have a majority deviation at one
of its three row pairs in any witnessing column. -/
theorem witnessed_bad_has_dev (a : X → Y → Γ) (g : X → X → Γ) (z w t : X)
    (x : Y) (hb : badRowTriangle g z w t) :
    rowRelative a z w x ≠ g z w ∨ rowRelative a w t x ≠ g w t ∨ rowRelative a z t x ≠ g z t := by
  by_contra! hn
  rcases hn with ⟨h₁,h₂,h₃⟩
  apply hb
  rw [← h₁,← h₂,← h₃,rowRelative_triangle]


/-- Bad witnessed row triangles are bounded by the deviation count times
three times the maximal column degree. -/
theorem witnessed_bad_count (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) (K : ℕ)
    (hK : ∀ x ∈ C, (columnRows R cross x).card ≤ K) :
    (witnessedRowTriples R C cross g).card ≤ 3*K*(rowDeviations R C cross a g).card := by
  let W := witnessedRowTriples R C cross g
  let D := rowDeviations R C cross a g
  have hW : ∀ t ∈ W, ∃ x ∈ C, cross t.1 x ∧ cross t.2.1 x ∧ cross t.2.2 x :=
    fun t ht => (mem_filter.mp ht).2
  let col (t : {t // t ∈ W}) : Y := Classical.choose (hW t.1 t.2)
  have hcol (t : {t // t ∈ W}) : col t ∈ C ∧ cross t.1.1 (col t) ∧
      cross t.1.2.1 (col t) ∧ cross t.1.2.2 (col t) := Classical.choose_spec (hW t.1 t.2)
  let H := D.sigma fun d => (univ : Finset (Fin 3)).product (columnRows R cross d.2.2)
  let f : {t // t ∈ W} → Sigma (fun _ : X×X×Y => Fin 3 × X) := fun t =>
    let x := col t
    let (z,w,v) := t.1
    if rowRelative a z w x ≠ g z w then ⟨(z,w,x),0,v⟩ else
      if rowRelative a w v x ≠ g w v then ⟨(w,v,x),1,z⟩ else ⟨(z,v,x),2,w⟩
  have hsub : W.attach.image f ⊆ H := by
    intro d hd
    obtain ⟨t,htAttach,rfl⟩ := mem_image.mp hd
    have htW := t.2
    obtain ⟨hc,hz,hw,hv⟩ := hcol t
    obtain ⟨hR,hbad⟩ := mem_filter.mp (mem_filter.mp htW).1
    obtain ⟨hzR,hwvR⟩ := mem_product.mp hR
    obtain ⟨hwR,hvR⟩ := mem_product.mp hwvR
    have hsplit := witnessed_bad_has_dev a g t.val.1 t.val.2.1 t.val.2.2 (col t) hbad
    rcases t with ⟨⟨z,w,v⟩,ht⟩
    change (if rowRelative a z w (col ⟨(z,w,v),ht⟩) ≠ g z w then
      ⟨(z,w,col ⟨(z,w,v),ht⟩),(0,v)⟩ else
      if rowRelative a w v (col ⟨(z,w,v),ht⟩) ≠ g w v then
      ⟨(w,v,col ⟨(z,w,v),ht⟩),(1,z)⟩ else
      ⟨(z,v,col ⟨(z,w,v),ht⟩),(2,w)⟩) ∈ H
    split_ifs with h₁ h₂
    · exact mem_sigma.mpr ⟨(mem_rowDeviations R C cross a g z w _).mpr
        ⟨hzR,hwR,hc,hz,hw,h₁⟩,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨hvR,hv⟩⟩⟩
    · exact mem_sigma.mpr ⟨(mem_rowDeviations R C cross a g w v _).mpr
        ⟨hwR,hvR,hc,hw,hv,h₂⟩,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨hzR,hz⟩⟩⟩
    · have h₃ := (hsplit.resolve_left h₁).resolve_left h₂
      exact mem_sigma.mpr ⟨(mem_rowDeviations R C cross a g z v _).mpr
        ⟨hzR,hvR,hc,hz,hv,h₃⟩,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨hwR,hw⟩⟩⟩
  let inv : Sigma (fun _ : X×X×Y => Fin 3 × X) → X×X×X := fun ⟨⟨z,w,x⟩,j,v⟩ =>
    if j = 0 then (z,w,v) else if j = 1 then (v,z,w) else (z,v,w)
  have hinv : ∀ t : {t // t ∈ W}, inv (f t) = t.val := by
    rintro ⟨⟨z,w,v⟩,ht⟩
    dsimp [f,inv]
    split_ifs <;> simp_all
  have hin : Set.InjOn f ↑W.attach := fun t _ u _ h => Subtype.ext (by rw [← hinv t,← hinv u,h])
  have hh := card_le_card hsub
  rw [card_image_of_injOn hin,card_attach] at hh
  refine hh.trans ?_
  change (D.sigma _).card ≤ _
  rw [card_sigma]
  calc
    _ ≤ ∑ _d ∈ D, 3*K := by
      apply sum_le_sum
      intro d hd
      rw [product_eq_sprod,card_product,card_univ]
      have hCd := (mem_rowDeviations R C cross a g d.1 d.2.1 d.2.2).mp hd |>.2.2.1
      exact Nat.mul_le_mul_left _ (hK _ hCd)
    _ = _ := by simp [D,mul_comm]

/-- Number of nonidentity edges of the complete row cochain. -/
def badRowPairs (R : Finset X) (g : X → X → Γ) : Finset (X×X) :=
  (R.product R).filter fun xy => g xy.1 xy.2 ≠ 1

omit [DecidableEq X] in
/-- Every bad row triple contributes exactly one bad edge in the
associated root gauge. -/
theorem root_gauge_sum (R : Finset X) (g : X → X → Γ) :
    ∑ r ∈ R, (badRowPairs R (gaugeRow g (fun z => (g r z)⁻¹))).card =
      (badRowTriples R g).card := by
  unfold badRowTriples badRowPairs
  simp only [card_filter,product_eq_sprod,sum_product]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro w hw
  have he : (gaugeRow g (fun z => (g r z)⁻¹) z w ≠ 1) ↔
    badRowTriangle g r z w := not_congr (root_gauge_iff g r z w)
  by_cases h : badRowTriangle g r z w
  · simp [h,he.mpr h]
  · simp [h,not_congr he |>.mpr h]

omit [DecidableEq X] in
/-- A root gauge makes at most the average number of row edges bad. -/
theorem exists_root_gauge_few (R : Finset X) (g : X → X → Γ) (hR : R.Nonempty) :
    ∃ r ∈ R, R.card*(badRowPairs R (gaugeRow g (fun z => (g r z)⁻¹))).card ≤
      (badRowTriples R g).card := by
  let f := fun r => (badRowPairs R (gaugeRow g (fun z => (g r z)⁻¹))).card
  obtain ⟨r,hr,hmin⟩ := exists_min_image R f hR
  refine ⟨r,hr,?_⟩
  calc
    _ = ∑ _w ∈ R, f r := by simp [f]
    _ ≤ ∑ w ∈ R, f w := sum_le_sum hmin
    _ = _ := root_gauge_sum R g

omit [DecidableEq X] [DecidableEq Y] in
/-- A gauge preserves the number of row-pair majority deviations. -/
theorem rowDeviations_gauge (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) (r : X → Γ) (c : Y → Γ) :
    rowDeviations R C cross (gaugeCross a r c) (gaugeRow g r) = rowDeviations R C cross a g := by
  ext t
  rcases t with ⟨z,w,x⟩
  rw [mem_rowDeviations,mem_rowDeviations]
  simp only [ne_eq,relative_gauge_preserves_dev]

/-- Actual nonidentity cross edges. -/
def badCrossEdges (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) : Finset (X×Y) :=
  (R.product C).filter fun xy => cross xy.1 xy.2 ∧ a xy.1 xy.2 ≠ 1

/-- Ordered unequal cross label pairs, summed over columns. -/
def unequalColumnPairs (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) : Finset (X×X×Y) :=
  (R.product (R.product C)).filter fun t =>
    cross t.1 t.2.2 ∧ cross t.2.1 t.2.2 ∧ a t.1 t.2.2 ≠ a t.2.1 t.2.2

/-- Unequal cross labels must either deviate from the majority
or correspond to a nonidentity majority row label. -/
theorem unequalColumnPairs_subset (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) :
    unequalColumnPairs R C cross a ⊆
      rowDeviations R C cross a g ∪
      ((badRowPairs R g).product C |>.image (fun t => (t.1.1,t.1.2,t.2))).filter
        (fun t => cross t.1 t.2.2 ∧ cross t.2.1 t.2.2) := by
  intro t ht
  rcases t with ⟨z,w,x⟩
  obtain ⟨hR,hc⟩ := mem_filter.mp ht
  obtain ⟨hz,hwx⟩ := mem_product.mp hR
  obtain ⟨hw,hx⟩ := mem_product.mp hwx
  by_cases hdev : rowRelative a z w x ≠ g z w
  · exact mem_union_left _ ((mem_rowDeviations R C cross a g z w x).mpr ⟨hz,hw,hx,hc.1,hc.2.1,hdev⟩)
  · have hg : g z w ≠ 1 := by
      intro hh
      apply hc.2.2
      have hf := not_ne_iff.mp hdev
      rw [hh] at hf
      exact mul_inv_eq_one.mp hf
    refine mem_union_right _ (mem_filter.mpr ⟨?_,hc.1,hc.2.1⟩)
    exact mem_image.mpr ⟨((z,w),x),mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,hg⟩,hx⟩,rfl⟩

/-- Total unequal column pairs bounded by deviations and bad row pairs. -/
theorem unequalColumnPairs_count (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) (U : ℕ)
    (hU : ∀ zw ∈ badRowPairs R g, (commonColumns C cross zw.1 zw.2).card ≤ U) :
    (unequalColumnPairs R C cross a).card ≤ (rowDeviations R C cross a g).card +
      U*(badRowPairs R g).card := by
  let P := badRowPairs R g
  let F := ((P.product C).image (fun t => (t.1.1,t.1.2,t.2))).filter
        (fun t => cross t.1 t.2.2 ∧ cross t.2.1 t.2.2)
  have h1 : (unequalColumnPairs R C cross a).card ≤ (rowDeviations R C cross a g ∪ F).card :=
    card_le_card (unequalColumnPairs_subset R C cross a g)
  let D := P.sigma fun zw => commonColumns C cross zw.1 zw.2
  let f : Sigma (fun _ : X×X => Y) → X×X×Y := fun x => (x.1.1,x.1.2,x.2)
  have hsub : F ⊆ D.image f := by
    intro t ht
    obtain ⟨ht,hx,hy⟩ := mem_filter.mp ht
    obtain ⟨⟨⟨z,w⟩,x⟩,htP,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hC⟩ := mem_product.mp htP
    exact mem_image.mpr ⟨⟨(z,w),x⟩,mem_sigma.mpr ⟨hp,mem_filter.mpr ⟨hC,hx,hy⟩⟩,rfl⟩
  have h2 : F.card ≤ U*P.card := by
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    change (P.sigma _).card ≤ _
    rw [card_sigma]
    calc
      _ ≤ ∑ _i ∈ P, U := by
        apply sum_le_sum
        intro zw hzw
        exact hU _ hzw
      _ = _ := by simp [mul_comm]
  exact h1.trans ((card_union_le _ _).trans (Nat.add_le_add_left h2 _))


omit [Group Γ] in
/-- The unequal column-pair count is the exact sum of column label
disagreements. -/
theorem unequalColumnPairs_sum (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) :
    (unequalColumnPairs R C cross a).card =
      ∑ x ∈ C, (labelDisagreements (columnRows R cross x) (fun z => a z x)).card := by
  let D := C.sigma fun x => labelDisagreements (columnRows R cross x) (fun z => a z x)
  let f : Sigma (fun _ : Y => X×X) → X×X×Y := fun x => (x.2.1,x.2.2,x.1)
  have hin : Function.Injective f := by
    rintro ⟨x,z,w⟩ ⟨y,u,v⟩ h
    simp only [f,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  have hE : unequalColumnPairs R C cross a = D.image f := by
    ext t
    rcases t with ⟨z,w,x⟩
    simp only [unequalColumnPairs,mem_filter,product_eq_sprod,Finset.mem_product]
    constructor
    · rintro ⟨⟨hz,hw,hx⟩,hcz,hcw,hneq⟩
      exact mem_image.mpr ⟨⟨x,z,w⟩,mem_sigma.mpr ⟨hx,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hz,hcz⟩,mem_filter.mpr ⟨hw,hcw⟩⟩,hneq⟩⟩,rfl⟩
    · intro h
      obtain ⟨⟨y,u,v⟩,hd,he⟩ := mem_image.mp h
      simp only [f,Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      obtain ⟨hx,hpair⟩ := mem_sigma.mp hd
      obtain ⟨hBoth,hneq⟩ := mem_filter.mp hpair
      obtain ⟨hz,hw⟩ := mem_product.mp hBoth
      exact ⟨⟨(mem_filter.mp hz).1,(mem_filter.mp hw).1,hx⟩,
        (mem_filter.mp hz).2,(mem_filter.mp hw).2,hneq⟩
  rw [hE,card_image_of_injOn hin.injOn]
  exact card_sigma _ _

/-- After a column gauge by a chosen majority label, the number of bad
cross edges is exactly the sum of the majority deviations. -/
theorem column_gauge_count (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (m : Y → Γ) :
    (badCrossEdges R C cross (gaugeCross a (fun _ => 1) (fun x => (m x)⁻¹))).card =
      ∑ x ∈ C, ((columnRows R cross x).card-
        labelFrequency (columnRows R cross x) (fun z => a z x) (m x)) := by
  let D := C.sigma fun x => (columnRows R cross x).filter (fun z => a z x ≠ m x)
  let f : Sigma (fun _ : Y => X) → X×Y := fun x => (x.2,x.1)
  have hin : Function.Injective f := by
    rintro ⟨x,z⟩ ⟨y,w⟩ h
    simp only [f,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩; rfl
  have hE : badCrossEdges R C cross (gaugeCross a (fun _ => 1) (fun x => (m x)⁻¹)) = D.image f := by
    ext t
    rcases t with ⟨z,x⟩
    simp only [badCrossEdges,mem_filter,product_eq_sprod,Finset.mem_product,gaugeCross,inv_one,one_mul,ne_eq,mul_inv_eq_one]
    constructor
    · rintro ⟨⟨hz,hx⟩,hc,hn⟩
      exact mem_image.mpr ⟨⟨x,z⟩,mem_sigma.mpr ⟨hx,mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hc⟩,hn⟩⟩,rfl⟩
    · intro h
      obtain ⟨⟨y,w⟩,hd,he⟩ := mem_image.mp h
      simp only [f,Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      obtain ⟨hx,hz⟩ := mem_sigma.mp hd
      exact ⟨⟨(mem_filter.mp (mem_filter.mp hz).1).1,hx⟩,
        (mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  rw [hE,card_image_of_injOn hin.injOn]
  change (C.sigma _).card = _
  rw [card_sigma]
  apply sum_congr rfl
  intro x hx
  let A := columnRows R cross x
  have he : (A.filter fun z => a z x ≠ m x) = A \ A.filter (fun z => a z x = m x) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  change (A.filter fun z => a z x ≠ m x).card = _
  rw [he,card_sdiff_of_subset (filter_subset _ _)]
  rfl

/-- The column majority gauges repair cross edge labels with cost bounded
by the original unequal-pair count divided by the minimum column degree. -/
theorem exists_column_gauge_few (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (L : ℕ)
    (hL : ∀ x ∈ C, L ≤ (columnRows R cross x).card) :
    ∃ c : Y → Γ, L*(badCrossEdges R C cross (gaugeCross a (fun _ => 1) c)).card ≤
      (unequalColumnPairs R C cross a).card := by
  choose m hm using fun x : Y => exists_majorityLabel (columnRows R cross x) (fun z => a z x)
  refine ⟨fun x => (m x)⁻¹,?_⟩
  rw [column_gauge_count,unequalColumnPairs_sum,mul_sum]
  apply sum_le_sum
  intro x hx
  refine (Nat.mul_le_mul_right _ (hL x hx)).trans ?_
  exact majority_deviation_bound _ _ _ (hm x)

/-- For every ordered row pair, count the ordered common-column pairs
with unequal relative labels. -/
def rectangleViolations (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) : ℕ :=
  ∑ zw ∈ R.product R, (labelDisagreements (commonColumns C cross zw.1 zw.2)
    (rowRelative a zw.1 zw.2)).card

omit [DecidableEq X] [DecidableEq Y] in
/-- Choose majority values independently for ordered row pairs. -/
theorem exists_row_majority (C : Finset Y) (cross : X → Y → Prop) (a : X → Y → Γ) :
    ∃ g : X → X → Γ, ∀ z w h,
      labelFrequency (commonColumns C cross z w) (rowRelative a z w) h ≤
        labelFrequency (commonColumns C cross z w) (rowRelative a z w) (g z w) := by
  choose g hg using fun z w => exists_majorityLabel (commonColumns C cross z w) (rowRelative a z w)
  exact ⟨g,hg⟩

/-- The row deviations split exactly according to ordered row pairs. -/
theorem rowDeviations_sum (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) :
    (rowDeviations R C cross a g).card =
      ∑ zw ∈ R.product R, ((commonColumns C cross zw.1 zw.2).card -
        labelFrequency (commonColumns C cross zw.1 zw.2) (rowRelative a zw.1 zw.2) (g zw.1 zw.2)) := by
  let D := (R.product R).sigma fun zw => (commonColumns C cross zw.1 zw.2).filter
    (fun x => rowRelative a zw.1 zw.2 x ≠ g zw.1 zw.2)
  let f : Sigma (fun _ : X×X => Y) → X×X×Y := fun x => (x.1.1,x.1.2,x.2)
  have hin : Function.Injective f := by
    rintro ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩ h
    simp only [f,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  have he : rowDeviations R C cross a g = D.image f := by
    ext t
    rcases t with ⟨z,w,x⟩
    rw [mem_rowDeviations]
    constructor
    · rintro ⟨hz,hw,hx,hcz,hcw,hn⟩
      exact mem_image.mpr ⟨⟨(z,w),x⟩,mem_sigma.mpr ⟨mem_product.mpr ⟨hz,hw⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hcz,hcw⟩,hn⟩⟩,rfl⟩
    · intro h
      obtain ⟨⟨⟨z',w'⟩,x'⟩,hd,he⟩ := mem_image.mp h
      simp only [f,Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      obtain ⟨hR,hC⟩ := mem_sigma.mp hd
      obtain ⟨hz,hw⟩ := mem_product.mp hR
      obtain ⟨hx,hn⟩ := mem_filter.mp hC
      exact ⟨hz,hw,(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2,hn⟩
  rw [he,card_image_of_injOn hin.injOn]
  change (Finset.sigma (R.product R) _).card = _
  rw [card_sigma]
  apply sum_congr rfl
  intro zw hzw
  let A := commonColumns C cross zw.1 zw.2
  let f := rowRelative a zw.1 zw.2
  let m := g zw.1 zw.2
  have he : (A.filter fun x => f x ≠ m) = A \ (A.filter fun x => f x = m) := by
    ext x; simp only [Finset.mem_filter,Finset.mem_sdiff]; tauto
  change (A.filter fun x => f x ≠ m).card = _
  rw [he,card_sdiff_of_subset (filter_subset _ _)]
  rfl

/-- The lower pair-codegree bound converts violated rectangles into
a bound on actual majority deviations. -/
theorem row_majority_deviation_count (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (g : X → X → Γ) (L : ℕ)
    (hL : ∀ z ∈ R, ∀ w ∈ R, L ≤ (commonColumns C cross z w).card)
    (hg : ∀ z w h, labelFrequency (commonColumns C cross z w) (rowRelative a z w) h ≤
      labelFrequency (commonColumns C cross z w) (rowRelative a z w) (g z w)) :
    L*(rowDeviations R C cross a g).card ≤ rectangleViolations R C cross a := by
  rw [rowDeviations_sum,rectangleViolations,mul_sum]
  apply sum_le_sum
  intro zw hzw
  obtain ⟨hz,hw⟩ := mem_product.mp hzw
  refine (Nat.mul_le_mul_right _ (hL _ hz _ hw)).trans ?_
  exact majority_deviation_bound _ _ _ (hg _ _)


omit [DecidableEq X] [DecidableEq Y] in
/-- Reversal exchanges relative-label frequencies by inversion. -/
theorem relative_frequency_reverse (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (z w : X) (h : Γ) :
    labelFrequency (commonColumns C cross w z) (rowRelative a w z) h =
      labelFrequency (commonColumns C cross z w) (rowRelative a z w) h⁻¹ := by
  unfold labelFrequency commonColumns
  congr 1
  ext x
  simp only [mem_filter,rowRelative_reverse a z w x]
  constructor <;> rintro ⟨⟨hx,h1,h2⟩,h3⟩
  · exact ⟨⟨hx,h2,h1⟩,by rw [← h3,inv_inv]⟩
  · exact ⟨⟨hx,h2,h1⟩,by rw [h3,inv_inv]⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Γ] in
theorem diagonal_relative (a : X → Y → Γ) (z : X) (x : Y) : rowRelative a z z x = 1 := by
  unfold rowRelative; simp

omit [DecidableEq Y] in
/-- An inverse-symmetric row majority cochain with diagonal identity exists,
without requiring majority uniqueness. -/
theorem exists_symmetric_row_majority [LinearOrder X] (C : Finset Y)
    (cross : X → Y → Prop) (a : X → Y → Γ) :
    ∃ g : X → X → Γ, (∀ z, g z z = 1) ∧ (∀ z w, g w z = (g z w)⁻¹) ∧
      (∀ z w h, labelFrequency (commonColumns C cross z w) (rowRelative a z w) h ≤
        labelFrequency (commonColumns C cross z w) (rowRelative a z w) (g z w)) := by
  obtain ⟨m,hm⟩ := exists_row_majority C cross a
  let g : X → X → Γ := fun z w => if z = w then 1 else if z < w then m z w else (m w z)⁻¹
  refine ⟨g,fun z => by simp [g],?_,?_⟩
  · intro z w
    by_cases h : z = w
    · subst w; simp [g]
    · rcases lt_or_gt_of_ne h with hl | hl
      · simp [g,h,Ne.symm h,hl,not_lt_of_gt hl]
      · simp [g,h,Ne.symm h,hl,not_lt_of_gt hl]
  · intro z w h
    by_cases he : z = w
    · subst w
      simp only [g,ite_true,labelFrequency,diagonal_relative]
      exact card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,trivial⟩)
    · rcases lt_or_gt_of_ne he with hl | hl
      · simpa [g,he,hl] using hm z w h
      · simp only [g,he,ite_false,not_lt_of_gt hl]
        rw [relative_frequency_reverse C cross a w z h,
          relative_frequency_reverse C cross a w z ((m w z)⁻¹),inv_inv]
        exact hm w z (h⁻¹)

omit [DecidableEq X] [DecidableEq Γ] in
/-- Repeated-vertex row triangles are good for an inverse-symmetric cochain. -/
theorem badRowTriangle_distinct (g : X → X → Γ) (hd : ∀ z, g z z = 1)
    (hi : ∀ z w, g w z = (g z w)⁻¹) (z w v : X)
    (hb : badRowTriangle g z w v) : z ≠ w ∧ z ≠ v ∧ w ≠ v := by
  unfold badRowTriangle at hb
  refine ⟨?_,?_,?_⟩
  · intro h; subst w; exact hb (by simp [hd])
  · intro h; subst v; exact hb (by rw [hi z w,hd]; simp)
  · intro h; subst v; exact hb (by simp [hd])

/-- Deterministic two-stage majority repair, using ordered pair and
triple counting. No commutativity or bound on the group order is needed.
The pair-codegree lower bound applies also on the diagonal; the upper
bound and cone condition apply only to distinct labels. -/
theorem two_stage_majority_repair [LinearOrder X]
    (R : Finset X) (C : Finset Y) (cross : X → Y → Prop)
    (a : X → Y → Γ) (Lr Lc Lb U K : ℕ)
    (hR : R.Nonempty)
    (hLr : ∀ z ∈ R, ∀ w ∈ R, Lr ≤ (commonColumns C cross z w).card)
    (hU : ∀ z ∈ R, ∀ w ∈ R, z ≠ w → (commonColumns C cross z w).card ≤ U)
    (hLb : ∀ x ∈ C, Lb ≤ (columnRows R cross x).card)
    (hK : ∀ x ∈ C, (columnRows R cross x).card ≤ K)
    (hLc : ∀ z ∈ R, ∀ w ∈ R, ∀ v ∈ R, z ≠ w → z ≠ v → w ≠ v →
      Lc ≤ (coneRows R C cross z w v).card) :
    ∃ r : X → Γ, ∃ c : Y → Γ, Lb*Lr*Lc*
      (badCrossEdges R C cross (gaugeCross a r c)).card ≤
        (Lc+9*K*U)*rectangleViolations R C cross a := by
  obtain ⟨g,hdiag,hinv,hg⟩ := exists_symmetric_row_majority C cross a
  let D := (rowDeviations R C cross a g).card
  let V := rectangleViolations R C cross a
  have hD : Lr*D ≤ V := row_majority_deviation_count R C cross a g Lr hLr hg
  have hW : Lc*(badRowTriples R g).card ≤ 3*R.card*(witnessedRowTriples R C cross g).card := by
    apply cone_test_count
    intro t ht
    obtain ⟨hR,hbad⟩ := mem_filter.mp ht
    obtain ⟨hz,hwv⟩ := mem_product.mp hR
    obtain ⟨hw,hv⟩ := mem_product.mp hwv
    obtain ⟨hn1,hn2,hn3⟩ := badRowTriangle_distinct g hdiag hinv _ _ _ hbad
    exact hLc _ hz _ hw _ hv hn1 hn2 hn3
  obtain ⟨r,hr,hP⟩ := exists_root_gauge_few R g hR
  let rr : X → Γ := fun z => (g r z)⁻¹
  let gg := gaugeRow g rr
  let aa := gaugeCross a rr (fun _ => 1)
  let P := (badRowPairs R gg).card
  have hP' : R.card * P ≤ (badRowTriples R g).card := hP
  have hwit := witnessed_bad_count R C cross a g K hK
  have hPL : Lc*P ≤ 9*K*D := by
    have h1 := Nat.mul_le_mul_left Lc hP'
    have h2 := h1.trans (hW.trans (Nat.mul_le_mul_left _ hwit))
    have h3 : R.card*(Lc*P) ≤ R.card*(9*K*D) := by
      convert h2 using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left h3 (card_pos.mpr hR)
  have hU' : ∀ zw ∈ badRowPairs R gg, (commonColumns C cross zw.1 zw.2).card ≤ U := by
    intro zw hzw
    obtain ⟨hmem,hbad⟩ := mem_filter.mp hzw
    obtain ⟨hz,hw⟩ := mem_product.mp hmem
    have hn : zw.1 ≠ zw.2 := by
      intro h
      apply hbad
      unfold gg gaugeRow
      rw [h,hdiag]
      simp
    exact hU _ hz _ hw hn
  have hune := unequalColumnPairs_count R C cross aa gg U hU'
  have hDg : rowDeviations R C cross aa gg = rowDeviations R C cross a g :=
    rowDeviations_gauge R C cross a g rr (fun _ => 1)
  rw [hDg] at hune
  obtain ⟨c,hB⟩ := exists_column_gauge_few R C cross aa Lb hLb
  have heq : gaugeCross aa (fun _ => 1) c = gaugeCross a rr c := by
    funext z x
    unfold aa gaugeCross
    simp [mul_assoc]
  rw [heq] at hB
  refine ⟨rr,c,?_⟩
  let B := (badCrossEdges R C cross (gaugeCross a rr c)).card
  have hB' : Lb*B ≤ D+U*P := hB.trans hune
  have h1 := Nat.mul_le_mul_left Lc hB'
  have h2 := Nat.mul_le_mul_left U hPL
  have h3 : Lc*(Lb*B) ≤ (Lc+9*K*U)*D := by
    have h := Nat.add_le_add_left h2 (Lc*D)
    convert h1.trans (by convert h using 1 ; ring) using 1 ; ring
  have h4 := Nat.mul_le_mul_left Lr h3
  have h5 := Nat.mul_le_mul_left (Lc+9*K*U) hD
  convert h4.trans (by convert h5 using 1 ; ring) using 1 ; ring

end Group
end RandomThresholds
