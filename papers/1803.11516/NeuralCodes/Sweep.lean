module

public import NeuralCodes.Collapse
public import NeuralCodes.Realization
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Sweeping polytopes in general position (Lemma 5.7)

A family of polytopes is given by finitely many closed half-spaces `⟪a_h, x⟫ ≤ b_h` of `ℝ^m`,
each owned by a neuron `i` or by the ambient polytope `K`. The region of a set of neurons `ν` is
the intersection of the half-spaces owned by `K` or by a neuron of `ν`; the region of `{i}` is
`P_i ∩ K` and the region of `∅` is `K`. The half-spaces are in general position when no point
lies on the boundary of more than `m` of them.

Sweeping `K` by a generic linear functional `f`: at the largest value `t*` over the faces `ν` of
the minimum of `f` on the region of `ν`, the minimum is attained at a vertex `x*` on the boundary
of exactly `m` half-spaces, `f` is a negative combination of their normals, and the faces whose
minimum is `t*` are the faces containing the set `σ` of neurons owning these half-spaces. They all
lie in the face `τ` of the neurons whose polytope contains `x*`. Removing them is the elementary
`m`-collapse induced by `σ`, and it leaves the nerve of the sets cut by the open half-space
`{f < t*}` (Lemma 5.7); when `σ = ∅` the nerve is the simplex on `τ`. If `K` is covered by the
`P_i`, then `σ ≠ τ`, because a point near `x*` lies in `K` and outside every `P_i`, `i ∈ τ`, when
`σ = τ`; so each step is an elementary collapse, and repeating it collapses the nerve to a point.

## Main results

* `NeuralCodes.HalfSpaces.lemma_5_7`: Lemma 5.7 for polytopes in general position.
* `NeuralCodes.HalfSpaces.paperCollapsible_nerve`: the sweep; covered polytopes in general
  position have collapsible nerves.
-/

@[expose] public section

open Set Finset Filter Topology PreAbstractSimplicialComplex Module

namespace NeuralCodes

/-- The simplicial complex of the nonempty sets of neurons with nonempty region, for regions
antitone in the set of neurons. -/
def nerveOf {n : ℕ} {α : Type*} (R : Finset (Fin n) → Set α) (hR : Antitone R) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := {ν | ν.Nonempty ∧ (R ν).Nonempty}
  isRelLowerSet_faces := by
    rintro ν ⟨hν, hR'⟩
    exact ⟨hν, fun ρ hρν hρ => ⟨hρ, hR'.mono (hR hρν)⟩⟩

theorem mem_nerveOf {n : ℕ} {α : Type*} {R : Finset (Fin n) → Set α} {hR : Antitone R}
    {ν : Finset (Fin n)} : ν ∈ nerveOf R hR ↔ ν.Nonempty ∧ (R ν).Nonempty :=
  Iff.rfl

/-- Finitely many closed half-spaces `⟪a h, x⟫ ≤ b h` of `ℝ^m`, each owned by a neuron
(`o h = some i`) or by the ambient polytope (`o h = none`). -/
structure HalfSpaces (m n : ℕ) (ι : Type*) where
  /-- The normals. -/
  a : ι → E m
  /-- The offsets. -/
  b : ι → ℝ
  /-- The owners. -/
  o : ι → Option (Fin n)

namespace HalfSpaces

variable {m n : ℕ} {ι : Type*} [Fintype ι] (A : HalfSpaces m n ι)

/-- The half-space `h` belongs to the region of `ν`: its owner is the ambient polytope or a
neuron of `ν`. -/
def Rel (ν : Finset (Fin n)) (h : ι) : Prop :=
  ∀ i ∈ A.o h, i ∈ ν

/-- The region of a set of neurons `ν`: the ambient polytope intersected with the polytopes of
the neurons of `ν`. -/
def region (ν : Finset (Fin n)) : Set (E m) :=
  {x | ∀ h, A.Rel ν h → inner ℝ (A.a h) x ≤ A.b h}

/-- The half-spaces with `x` on their boundary. -/
noncomputable def act (x : E m) : Finset (ι) :=
  Finset.univ.filter fun h => inner ℝ (A.a h) x = A.b h

/-- General position: no point lies on the boundary of more than `m` half-spaces. -/
def GP : Prop :=
  ∀ x, (A.act x).card ≤ m

/-- A vertex: the normals of the half-spaces with `x` on their boundary span `ℝ^m`. -/
def IsVertex (x : E m) : Prop :=
  Submodule.span ℝ (A.a '' ↑(A.act x)) = ⊤

/-- A generic linear functional: it is not a combination of fewer than `m` normals, and it takes
distinct values at distinct vertices. -/
def Generic (f : E m) : Prop :=
  (∀ S : Finset (ι), S.card < m → f ∉ Submodule.span ℝ (A.a '' ↑S)) ∧
    ∀ v w, A.IsVertex v → A.IsVertex w → inner ℝ f v = inner ℝ f w → v = w

omit [Fintype ι] in
theorem antitone_region : Antitone A.region :=
  fun _ _ hνν' _ hx h hh => hx h fun i hi => hνν' (hh i hi)

omit [Fintype ι] in
theorem antitone_region_inter (f : E m) (t : ℝ) :
    Antitone fun ν => A.region ν ∩ {x | inner ℝ f x ≤ t} :=
  fun _ _ hνν' => Set.inter_subset_inter_left _ (A.antitone_region hνν')

/-- The nerve of the regions of the neurons. -/
def nerve : PreAbstractSimplicialComplex (Fin n) :=
  nerveOf A.region A.antitone_region

/-- The nerve of the regions cut by the sublevel set `{⟪f, x⟫ ≤ t}`. -/
def sublevelNerve (f : E m) (t : ℝ) : PreAbstractSimplicialComplex (Fin n) :=
  nerveOf (fun ν => A.region ν ∩ {x | inner ℝ f x ≤ t}) (A.antitone_region_inter f t)

/-- The nerve of the regions cut by a set `H`; for an open half-space `H`, the nerve of the
`P_i ∩ K ∩ H` in Lemma 5.7. -/
def nerveInter (H : Set (E m)) : PreAbstractSimplicialComplex (Fin n) :=
  nerveOf (fun ν => A.region ν ∩ H) fun _ _ hνν' =>
    Set.inter_subset_inter_left _ (A.antitone_region hνν')

variable {A}

theorem mem_act {x : E m} {h : ι} : h ∈ A.act x ↔ inner ℝ (A.a h) x = A.b h := by
  simp [act]

omit [Fintype ι] in
theorem region_antitone {ν ν' : Finset (Fin n)} (hνν' : ν ⊆ ν') : A.region ν' ⊆ A.region ν :=
  A.antitone_region hνν'

omit [Fintype ι] in
theorem region_subset_region_empty (ν : Finset (Fin n)) : A.region ν ⊆ A.region ∅ :=
  region_antitone (Finset.empty_subset ν)

omit [Fintype ι] in
theorem isClosed_region (ν : Finset (Fin n)) : IsClosed (A.region ν) := by
  have : A.region ν = ⋂ h, ⋂ (_ : A.Rel ν h), {x | inner ℝ (A.a h) x ≤ A.b h} := by
    ext x; simp [region]
  rw [this]
  exact isClosed_iInter fun h => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const

omit [Fintype ι] in
theorem mem_region_iff {ν : Finset (Fin n)} (hν : ν.Nonempty) {x : E m} :
    x ∈ A.region ν ↔ ∀ i ∈ ν, x ∈ A.region {i} := by
  refine ⟨fun hx i hi => region_antitone (Finset.singleton_subset_iff.mpr hi) hx, fun hx => ?_⟩
  intro h hh
  cases ho : A.o h with
  | none =>
    obtain ⟨i, hi⟩ := hν
    exact hx i hi h fun j hj => by simp [ho] at hj
  | some j =>
    exact hx j (hh j (by simp [ho])) h fun k hk => by simp_all

omit [Fintype ι] in
theorem mem_sublevelNerve {f : E m} {t : ℝ} {ν : Finset (Fin n)} :
    ν ∈ A.sublevelNerve f t ↔ ν.Nonempty ∧ ∃ x ∈ A.region ν, inner ℝ f x ≤ t := by
  exact Iff.rfl

omit [Fintype ι] in
theorem mem_nerveInter {H : Set (E m)} {ν : Finset (Fin n)} :
    ν ∈ A.nerveInter H ↔ ν.Nonempty ∧ ∃ x ∈ A.region ν, x ∈ H := by
  exact Iff.rfl

theorem inner_add_smul (v x d : E m) (s : ℝ) :
    inner ℝ v (x + s • d) = inner ℝ v x + s * inner ℝ v d := by
  rw [inner_add_right, real_inner_smul_right]

/-- Moving from a point of a region in a direction that does not leave the half-spaces with the
point on their boundary stays in the region for small times. -/
theorem eventually_mem_region {ν : Finset (Fin n)} {x d : E m} (hx : x ∈ A.region ν)
    (hd : ∀ h, A.Rel ν h → h ∈ A.act x → inner ℝ (A.a h) d ≤ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • d ∈ A.region ν := by
  have key : ∀ h, ∀ᶠ s in 𝓝[>] (0 : ℝ), A.Rel ν h → inner ℝ (A.a h) (x + s • d) ≤ A.b h := by
    intro h
    by_cases hact : h ∈ A.act x
    · refine eventually_nhdsWithin_of_forall fun s (hs : 0 < s) hh => ?_
      rw [inner_add_smul, mem_act.mp hact]
      nlinarith [hd h hh hact]
    · by_cases hh : A.Rel ν h
      · have hlt : inner ℝ (A.a h) x < A.b h := lt_of_le_of_ne (hx h hh) (by simpa [mem_act]
          using hact)
        have hc : Continuous fun s : ℝ => inner ℝ (A.a h) (x + s • d) :=
          continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
        have ht := hc.tendsto 0
        simp only [zero_smul, add_zero] at ht
        exact ((ht.eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds).mono
          fun s hs _ => hs.le
      · exact Eventually.of_forall fun _ h' => absurd h' hh
  have := Filter.eventually_all.mpr key
  exact this.mono fun s hs h hh => hs h hh

omit [Fintype ι] in
theorem finrank_span_le_card (S : Finset (ι)) :
    finrank ℝ (Submodule.span ℝ (A.a '' ↑S)) ≤ S.card := by
  classical
  have := finrank_span_finset_le_card (R := ℝ) (S.image A.a)
  rw [Finset.coe_image] at this
  exact this.trans Finset.card_image_le

omit [Fintype ι] in
theorem card_le_of_span_eq_top {S : Finset (ι)}
    (hS : Submodule.span ℝ (A.a '' ↑S) = ⊤) : m ≤ S.card := by
  have := finrank_span_le_card (A := A) S
  rwa [hS, finrank_top, finrank_euclideanSpace_fin] at this

theorem card_act_eq (hGP : A.GP) {x : E m} (hx : A.IsVertex x) : (A.act x).card = m :=
  le_antisymm (hGP x) (card_le_of_span_eq_top hx)

/-- A vector orthogonal to the normals at a vertex is zero. -/
theorem eq_zero_of_inner_act {x d : E m} (hx : A.IsVertex x)
    (hd : ∀ h ∈ A.act x, inner ℝ (A.a h) d = 0) : d = 0 := by
  have hle : Submodule.span ℝ (A.a '' ↑(A.act x)) ≤
      LinearMap.ker (innerSL ℝ d).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    rw [real_inner_comm]
    exact hd h hh
  rw [show Submodule.span ℝ (A.a '' ↑(A.act x)) = ⊤ from hx] at hle
  have : inner ℝ d d = 0 := by simpa using hle (Submodule.mem_top (x := d))
  exact inner_self_eq_zero.mp this

/-- At a vertex, the inner products with the normals can be prescribed. -/
theorem exists_inner_eq (hGP : A.GP) {x : E m} (hx : A.IsVertex x) (g : ι → ℝ) :
    ∃ d : E m, ∀ h ∈ A.act x, inner ℝ (A.a h) d = g h := by
  let T : E m →ₗ[ℝ] (↥(A.act x) → ℝ) :=
    LinearMap.pi fun h => (innerSL ℝ (A.a h)).toLinearMap
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    exact eq_zero_of_inner_act hx fun h hh => by simpa [T] using congrFun hd ⟨h, hh⟩
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [card_act_eq hGP hx])).mp hinj
  obtain ⟨d, hd⟩ := hsurj fun h => g h
  exact ⟨d, fun h hh => by simpa [T] using congrFun hd ⟨h, hh⟩⟩

/-- An extreme point of a region is a vertex, and its active half-spaces belong to the region. -/
theorem isVertex_of_mem_extremePoints (hGP : A.GP) {ν : Finset (Fin n)} {x : E m}
    (hx : x ∈ (A.region ν).extremePoints ℝ) :
    A.IsVertex x ∧ ∀ h ∈ A.act x, A.Rel ν h := by
  classical
  set S := (A.act x).filter (A.Rel ν) with hSdef
  have hspan : Submodule.span ℝ (A.a '' ↑S) = ⊤ := by
    by_contra hne
    set W := Submodule.span ℝ (A.a '' ↑S)
    have hWo : Wᗮ ≠ ⊥ := fun h => hne (Submodule.orthogonal_eq_bot_iff.mp h)
    obtain ⟨d, hdW, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWo
    have horth : ∀ h, A.Rel ν h → h ∈ A.act x → inner ℝ (A.a h) d = 0 := fun h hh ha =>
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_image_of_mem _ (by simp [S, ha, hh]))) hdW
    have e1 := eventually_mem_region (d := d) hx.1 fun h hh ha => (horth h hh ha).le
    have e2 := eventually_mem_region (d := -d) hx.1 fun h hh ha => by
      rw [inner_neg_right, horth h hh ha, neg_zero]
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := ((e1.and e2).and eventually_mem_nhdsWithin).exists
    have hseg : x ∈ openSegment ℝ (x + s • -d) (x + s • d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have hxx := ((mem_extremePoints.mp hx).2 _ h2 _ h1 hseg).2
    have hsd : s • d = 0 := by simpa using hxx
    rcases smul_eq_zero.mp hsd with h | h
    · exact (ne_of_gt (show (0 : ℝ) < s from hs)) h
    · exact hd0 h
  have hSeq : S = A.act x := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    ((hGP x).trans (card_le_of_span_eq_top hspan))
  refine ⟨show Submodule.span ℝ (A.a '' ↑(A.act x)) = ⊤ by rw [← hSeq]; exact hspan,
    fun h hh => ?_⟩
  rw [← hSeq] at hh
  exact (Finset.mem_filter.mp hh).2

/-- On a nonempty region of a bounded ambient polytope, a linear functional attains its minimum
at a vertex whose active half-spaces belong to the region. -/
theorem exists_vertex_isMinOn (hGP : A.GP) (hb : Bornology.IsBounded (A.region ∅)) (f : E m)
    {ν : Finset (Fin n)} (hne : (A.region ν).Nonempty) :
    ∃ x ∈ A.region ν, (∀ y ∈ A.region ν, inner ℝ f x ≤ inner ℝ f y) ∧ A.IsVertex x ∧
      ∀ h ∈ A.act x, A.Rel ν h := by
  have hc : IsCompact (A.region ν) := Metric.isCompact_of_isClosed_isBounded
    (isClosed_region ν) (hb.subset (region_subset_region_empty ν))
  have hcont : Continuous fun x : E m => inner ℝ f x := continuous_const.inner continuous_id
  obtain ⟨x₀, hx₀, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  set M := {x ∈ A.region ν | inner ℝ f x ≤ inner ℝ f x₀}
  have hMmin : ∀ x ∈ M, ∀ y ∈ A.region ν, inner ℝ f x ≤ inner ℝ f y :=
    fun x hx y hy => hx.2.trans (hmin hy)
  have hMc : IsCompact M := hc.of_isClosed_subset
    ((isClosed_region ν).inter (isClosed_le hcont continuous_const)) (sep_subset _ _)
  have hext : IsExtreme ℝ (A.region ν) M := by
    refine ⟨sep_subset _ _, fun x₁ hx₁ x₂ hx₂ x hx hseg => ?_⟩
    obtain ⟨a, b, ha, hb', hab, rfl⟩ := hseg
    have e : inner ℝ f (a • x₁ + b • x₂) = a * inner ℝ f x₁ + b * inner ℝ f x₂ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := hMmin _ hx x₁ hx₁
    have h2 := hMmin _ hx x₂ hx₂
    rw [e] at h1 h2
    set u := inner ℝ f x₁
    set v := inner ℝ f x₂
    have hu : u = a * u + b * u := by rw [← add_mul, hab, one_mul]
    have hv : v = a * v + b * v := by rw [← add_mul, hab, one_mul]
    have huv : u ≤ v := le_of_mul_le_mul_left (by linarith) ha
    have hbuv : b * u ≤ b * v := mul_le_mul_of_nonneg_left huv hb'.le
    refine ⟨hx₁, ?_⟩
    have := hx.2
    rw [e] at this
    linarith
  obtain ⟨x, hx⟩ := hMc.extremePoints_nonempty ⟨x₀, hx₀, le_rfl⟩
  have hxR := hext.extremePoints_subset_extremePoints hx
  exact ⟨x, hxR.1, hMmin x hx.1, isVertex_of_mem_extremePoints hGP hxR⟩

/-- At a vertex, every vector is a combination of the active normals. -/
theorem exists_coeff {x : E m} (hx : A.IsVertex x) (f : E m) :
    ∃ c : ι → ℝ, ∑ h ∈ A.act x, c h • A.a h = f := by
  have : f ∈ Submodule.span ℝ (A.a '' ↑(A.act x)) := by
    rw [show Submodule.span ℝ (A.a '' ↑(A.act x)) = ⊤ from hx]
    exact Submodule.mem_top
  exact (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp this

/-- A negative combination of the active normals at `x` is minimized at `x` on the intersection
of the active half-spaces. -/
theorem inner_le_of_coeff {f x : E m} {c : ι → ℝ}
    (hc : ∑ h ∈ A.act x, c h • A.a h = f) (hneg : ∀ h ∈ A.act x, c h ≤ 0) {y : E m}
    (hy : ∀ h ∈ A.act x, inner ℝ (A.a h) y ≤ A.b h) : inner ℝ f x ≤ inner ℝ f y := by
  rw [← hc, sum_inner, sum_inner]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [real_inner_smul_left, real_inner_smul_left, mem_act.mp hh]
  exact mul_le_mul_of_nonpos_left (hy h hh) (hneg h hh)

/-- At a vertex minimizing a generic functional on a region, the functional is a combination of
the active normals with negative coefficients. -/
theorem coeff_neg (hGP : A.GP) {f : E m} (hf : A.Generic f) {ν : Finset (Fin n)} {x : E m}
    (hx : x ∈ A.region ν) (hmin : ∀ y ∈ A.region ν, inner ℝ f x ≤ inner ℝ f y)
    (hv : A.IsVertex x) {c : ι → ℝ} (hc : ∑ h ∈ A.act x, c h • A.a h = f) :
    ∀ h ∈ A.act x, c h < 0 := by
  classical
  intro h₀ hh₀
  have hne : c h₀ ≠ 0 := by
    intro h0
    refine hf.1 ((A.act x).erase h₀) ?_ ?_
    · exact (Finset.card_erase_lt_of_mem hh₀).trans_eq (card_act_eq hGP hv)
    · rw [← hc]
      refine Submodule.sum_mem _ fun h hh => ?_
      by_cases hh' : h = h₀
      · rw [hh', h0, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨h, Finset.mem_erase.mpr ⟨hh', hh⟩, rfl⟩)
  by_contra hpos
  have hpos' : 0 < c h₀ := lt_of_le_of_ne (not_lt.mp hpos) (Ne.symm hne)
  obtain ⟨d, hd⟩ := exists_inner_eq hGP hv fun h => if h = h₀ then -1 else 0
  have hfd : inner ℝ f d = -c h₀ := by
    rw [← hc, sum_inner, Finset.sum_eq_single h₀]
    · rw [real_inner_smul_left, hd h₀ hh₀]
      simp
    · intro h hh hne'
      rw [real_inner_smul_left, hd h hh]
      simp [hne']
    · intro h; exact absurd hh₀ h
  have ev := eventually_mem_region (d := d) hx fun h _ ha => by
    rw [hd h ha]
    split_ifs <;> norm_num
  obtain ⟨s, hs1, hs2⟩ := (ev.and eventually_mem_nhdsWithin).exists
  have := hmin _ hs1
  rw [inner_add_smul, hfd] at this
  have : (0 : ℝ) < s := hs2
  nlinarith

/-- The vertices form a finite set. -/
theorem finite_vertices : {x : E m | A.IsVertex x}.Finite := by
  refine Set.Finite.of_finite_image (f := A.act) (Set.toFinite _) ?_
  intro x hx y _ hxy
  have hd : ∀ h ∈ A.act x, inner ℝ (A.a h) (x - y) = 0 := fun h hh => by
    have hh' : h ∈ A.act y := hxy ▸ hh
    rw [inner_sub_right, mem_act.mp hh, mem_act.mp hh', sub_self]
  exact sub_eq_zero.mp (eq_zero_of_inner_act hx hd)

/-- Generic linear functionals exist. -/
theorem exists_generic : ∃ f, A.Generic f := by
  classical
  set V := {x : E m | A.IsVertex x}
  have : Finite V := A.finite_vertices.to_subtype
  let H : {S : Finset (ι) // S.card < m} ⊕ {p : V × V // p.1 ≠ p.2} →
      Submodule ℝ (E m) := fun i => match i with
    | .inl S => Submodule.span ℝ (A.a '' ↑S.1)
    | .inr p => (ℝ ∙ ((p.1.1 : E m) - p.1.2))ᗮ
  have hH : ∀ i, H i ≠ ⊤ := by
    rintro (⟨S, hS⟩ | ⟨⟨v, w⟩, hvw⟩) htop
    · exact absurd (card_le_of_span_eq_top htop) (not_le.mpr hS)
    · have hmem : (v : E m) - w ∈ (ℝ ∙ ((v : E m) - w))ᗮ := by
        change _ ∈ H (.inr ⟨(v, w), hvw⟩)
        rw [htop]; exact Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      exact hvw (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hmem)))
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H hH
  refine ⟨f, fun S hS => hf (.inl ⟨S, hS⟩), fun v w hv hw hvw => ?_⟩
  by_contra hne
  apply hf (.inr ⟨(⟨v, hv⟩, ⟨w, hw⟩), fun h => hne (congrArg Subtype.val h)⟩)
  change f ∈ (ℝ ∙ (v - w))ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, real_inner_comm,
    real_inner_comm f w, hvw, sub_self]

/-- The neurons owning the half-spaces with `x` on their boundary. -/
noncomputable def owners (x : E m) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ h ∈ A.act x, A.o h = some i

theorem rel_act_iff {x : E m} {ν : Finset (Fin n)} :
    (∀ h ∈ A.act x, A.Rel ν h) ↔ A.owners x ⊆ ν := by
  constructor
  · intro H i hi
    obtain ⟨h, hh, ho⟩ := (Finset.mem_filter.mp hi).2
    exact H h hh i (Option.mem_def.mpr ho)
  · intro H h hh i hi
    exact H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, Option.mem_def.mp hi⟩)

omit [Fintype ι] in
theorem rel_empty_iff {h : ι} : A.Rel ∅ h ↔ A.o h = none := by
  cases ho : A.o h with
  | none => exact ⟨fun _ => rfl, fun _ i hi => by simp [ho] at hi⟩
  | some i => exact ⟨fun H => absurd (H i (by simp [ho])) (Finset.notMem_empty i),
      fun H => by simp at H⟩

omit [Fintype ι] in
theorem rel_singleton_of {h : ι} {i : Fin n} (ho : A.o h = some i) : A.Rel {i} h :=
  fun j hj => by
    rw [Option.mem_def, ho, Option.some_inj] at hj
    simp [hj]

open Classical in
/-- The neurons whose polytope contains `x`. -/
noncomputable def inside {ι : Type*} (A : HalfSpaces m n ι) (x : E m) : Finset (Fin n) :=
  Finset.univ.filter fun i => x ∈ A.region {i}

omit [Fintype ι] in
theorem mem_inside {x : E m} {i : Fin n} : i ∈ A.inside x ↔ x ∈ A.region {i} := by
  simp [inside]

/-- In general position, at most `m` neurons own a half-space with `x` on its boundary. -/
theorem card_owners_le (hGP : A.GP) (x : E m) : (A.owners x).card ≤ m := by
  classical
  have hsub : A.owners x ⊆ (A.act x).biUnion fun h => (A.o h).toFinset := by
    intro i hi
    obtain ⟨h, hh, ho⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨h, hh, by simp [ho]⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun h _ => ?_).trans ?_
  · cases A.o h <;> simp
  · simpa using hGP x

omit [Fintype ι] in
/-- If the ambient polytope lies in the ball of radius `r`, the sublevel nerve at `‖f‖ * r` is the
nerve. -/
theorem nerve_eq_sublevelNerve {r : ℝ} (hr : A.region ∅ ⊆ Metric.closedBall 0 r) (f : E m) :
    A.nerve = A.sublevelNerve f (‖f‖ * r) := by
  refine SetLike.ext fun ν => ?_
  rw [mem_sublevelNerve]
  change ν.Nonempty ∧ (A.region ν).Nonempty ↔ _
  refine and_congr_right fun _ => ⟨fun ⟨x, hx⟩ => ⟨x, hx, ?_⟩, fun ⟨x, hx, _⟩ => ⟨x, hx⟩⟩
  have := hr (region_subset_region_empty ν hx)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact (real_inner_le_norm f x).trans (mul_le_mul_of_nonneg_left this (norm_nonneg f))

/-- **One step of the sweep.** For a generic functional `f` and a nonempty sublevel nerve, let
`x₀` be the vertex at which the largest of the minima of `f` over the regions of the faces is
attained, `σ` the set of neurons owning a half-space with `x₀` on its boundary, and `τ` the set
of neurons whose polytope contains `x₀`. Then `x₀` lies in `K`, `σ ⊆ τ`, every face containing
`σ` lies in `τ`, `f ≥ ⟪f, x₀⟫` on the region of every set containing `σ`, and removing the faces
containing `σ` leaves the nerve of a lower sublevel set. -/
theorem exists_sweep_vertex (hGP : A.GP) (hb : Bornology.IsBounded (A.region ∅)) {f : E m}
    (hf : A.Generic f) {t : ℝ} (hne : (A.sublevelNerve f t).faces.Nonempty) :
    ∃ x₀, A.IsVertex x₀ ∧ inner ℝ f x₀ ≤ t ∧ x₀ ∈ A.region ∅ ∧ A.owners x₀ ⊆ A.inside x₀ ∧
      (A.inside x₀).Nonempty ∧
      (∀ ν ∈ A.sublevelNerve f t, A.owners x₀ ⊆ ν → ν ⊆ A.inside x₀) ∧
      (∀ ν, A.owners x₀ ⊆ ν → ∀ y ∈ A.region ν, inner ℝ f x₀ ≤ inner ℝ f y) ∧
      ∃ t₁ < inner ℝ f x₀, deletion (A.sublevelNerve f t) (A.owners x₀) =
        A.sublevelNerve f t₁ := by
  classical
  set F := (A.sublevelNerve f t).faces with hF
  have hreg : ∀ ν ∈ F, (A.region ν).Nonempty := fun ν hν => by
    obtain ⟨-, x, hx, -⟩ := mem_sublevelNerve.mp hν
    exact ⟨x, hx⟩
  have hmin : ∀ ν, ∃ x, ν ∈ F → x ∈ A.region ν ∧
      (∀ y ∈ A.region ν, inner ℝ f x ≤ inner ℝ f y) ∧ A.IsVertex x ∧
        ∀ h ∈ A.act x, A.Rel ν h := by
    intro ν
    by_cases hν : ν ∈ F
    · obtain ⟨x, hx⟩ := exists_vertex_isMinOn hGP hb f (hreg ν hν)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hν⟩
  choose xm hxm using hmin
  obtain ⟨ν₀, hν₀, hmax⟩ :=
    Set.exists_max_image F (fun ν => inner ℝ f (xm ν)) (Set.toFinite _) hne
  obtain ⟨hx₀R, hx₀min, hx₀v, hx₀rel⟩ := hxm ν₀ hν₀
  set x₀ := xm ν₀ with hx₀def
  obtain ⟨c, hc⟩ := exists_coeff hx₀v f
  have hcneg := coeff_neg hGP hf hx₀R hx₀min hx₀v hc
  -- every region whose half-spaces include the active ones lies above `t* = ⟪f, x₀⟫`
  have hge : ∀ ν, A.owners x₀ ⊆ ν → ∀ y ∈ A.region ν, inner ℝ f x₀ ≤ inner ℝ f y :=
    fun ν hσν y hy => inner_le_of_coeff hc (fun h hh => (hcneg h hh).le)
      fun h hh => hy h (rel_act_iff.mpr hσν h hh)
  have ht : inner ℝ f x₀ ≤ t := by
    obtain ⟨-, y, hy, hyt⟩ := mem_sublevelNerve.mp hν₀
    exact (hx₀min y hy).trans hyt
  have htop : ∀ ν ∈ F, inner ℝ f (xm ν) = inner ℝ f x₀ → xm ν = x₀ :=
    fun ν hν he => hf.2 _ _ (hxm ν hν).2.2.1 hx₀v he
  have hσ : ∀ ν ∈ F, A.owners x₀ ⊆ ν → x₀ ∈ A.region ν := by
    intro ν hν hσν
    have h1 := hge ν hσν _ (hxm ν hν).1
    rw [← htop ν hν (le_antisymm (hmax ν hν) h1)]
    exact (hxm ν hν).1
  have hντ : ∀ ν ∈ F, A.owners x₀ ⊆ ν → ν ⊆ A.inside x₀ := fun ν hν hσν i hi =>
    mem_inside.mpr (region_antitone (Finset.singleton_subset_iff.mpr hi) (hσ ν hν hσν))
  have hσν₀ : A.owners x₀ ⊆ ν₀ := rel_act_iff.mp hx₀rel
  have hν₀τ : ν₀ ⊆ A.inside x₀ := hντ ν₀ hν₀ hσν₀
  -- the faces not containing `σ` have their minima below `t*`
  have hlt : ∀ ν ∈ F, ¬ A.owners x₀ ⊆ ν → inner ℝ f (xm ν) < inner ℝ f x₀ := by
    intro ν hν hσν
    refine lt_of_le_of_ne (hmax ν hν) fun he => hσν ?_
    apply rel_act_iff.mp
    rw [← htop ν hν he]
    exact (hxm ν hν).2.2.2
  obtain ⟨t₁, ht₁, ht₁D⟩ : ∃ t₁ < inner ℝ f x₀,
      ∀ ν ∈ F, ¬ A.owners x₀ ⊆ ν → inner ℝ f (xm ν) ≤ t₁ := by
    by_cases hD : {ν | ν ∈ F ∧ ¬ A.owners x₀ ⊆ ν}.Nonempty
    · obtain ⟨ν₁, hν₁, hmax₁⟩ :=
        Set.exists_max_image _ (fun ν => inner ℝ f (xm ν)) (Set.toFinite _) hD
      exact ⟨_, hlt ν₁ hν₁.1 hν₁.2, fun ν hν hσν => hmax₁ ν ⟨hν, hσν⟩⟩
    · exact ⟨inner ℝ f x₀ - 1, by linarith, fun ν hν hσν => absurd ⟨ν, hν, hσν⟩ hD⟩
  refine ⟨x₀, hx₀v, ht, region_subset_region_empty ν₀ hx₀R, hσν₀.trans hν₀τ,
    (mem_sublevelNerve.mp hν₀).1.mono hν₀τ, hντ, hge, t₁, ht₁, ?_⟩
  refine SetLike.ext fun ν => ?_
  rw [mem_deletion, mem_sublevelNerve]
  constructor
  · rintro ⟨hν, hσν⟩
    exact ⟨(mem_sublevelNerve.mp hν).1, xm ν, (hxm ν hν).1, ht₁D ν hν hσν⟩
  · rintro ⟨hne', y, hy, hys⟩
    have hνF : ν ∈ F := mem_sublevelNerve.mpr ⟨hne', y, hy, (hys.trans ht₁.le).trans ht⟩
    exact ⟨hνF, fun hσν => absurd ((hge ν hσν y hy).trans hys) (not_le.mpr ht₁)⟩

/-- The sweep: the nerve of the regions cut by a sublevel set of a generic functional collapses
to a point, by induction on the number of faces, each step being `exists_sweep_vertex`. -/
theorem paperCollapsible_sublevelNerve (hGP : A.GP) (hb : Bornology.IsBounded (A.region ∅))
    (hcov : ∀ x ∈ A.region ∅, ∃ i, x ∈ A.region {i}) {f : E m} (hf : A.Generic f) :
    ∀ (k : ℕ) (t : ℝ), (A.sublevelNerve f t).faces.ncard ≤ k →
      (A.sublevelNerve f t).faces.Nonempty → PaperCollapsible (A.sublevelNerve f t) := by
  classical
  intro k
  induction k with
  | zero =>
    intro t hk hne
    exact absurd ((Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hk)) hne.ne_empty
  | succ k ih =>
    intro t hk hne
    obtain ⟨x₀, hx₀v, ht, hx₀K, hστ, hτne, hντ, -, t₁, -, hdel⟩ :=
      exists_sweep_vertex hGP hb hf hne
    set F := (A.sublevelNerve f t).faces with hF
    set σ := A.owners x₀ with hσdef
    set τ := A.inside x₀ with hτdef
    have hτR : x₀ ∈ A.region τ := (mem_region_iff hτne).mpr fun i hi => mem_inside.mp hi
    have hmemF : ∀ ν, ν.Nonempty → ν ⊆ τ → ν ∈ F := fun ν hne' hντ' =>
      mem_sublevelNerve.mpr ⟨hne', x₀, region_antitone hντ' hτR, ht⟩
    by_cases hσe : σ = ∅
    · -- every face lies in `τ`: the nerve is the simplex on `τ`
      have hsimp : A.sublevelNerve f t = simplex τ := by
        refine SetLike.ext fun ν => ?_
        rw [mem_simplex]
        constructor
        · intro hν
          exact ⟨(mem_sublevelNerve.mp hν).1, hντ ν hν (hσe ▸ Finset.empty_subset ν)⟩
        · rintro ⟨hne', hsub⟩
          exact hmemF ν hne' hsub
      rw [hsimp]
      exact (proposition_B_2 _).mpr (collapsible_simplex hτne)
    have hσne : σ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hσe
    have hσF : σ ∈ F := hmemF σ hσne hστ
    -- `σ ≠ τ`: otherwise a point near `x₀` lies in `K` and in no `P_i`
    have hστ' : σ ≠ τ := by
      intro hστeq
      obtain ⟨d, hd⟩ := exists_inner_eq hGP hx₀v fun h => if A.o h = none then 0 else 1
      have e1 := eventually_mem_region (ν := ∅) (d := d) hx₀K
        fun h hh ha => by rw [hd h ha]; simp [rel_empty_iff.mp hh]
      have e2 : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), i ∉ τ → x₀ + s • d ∉ A.region {i} := by
        intro i
        by_cases hi : i ∈ τ
        · exact Eventually.of_forall fun _ h => absurd hi h
        · have hx₀i : x₀ ∉ A.region {i} := fun h => hi (mem_inside.mpr h)
          have hc' : Continuous fun s : ℝ => x₀ + s • d :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hlim : Tendsto (fun s : ℝ => x₀ + s • d) (𝓝[>] 0) (𝓝 x₀) := by
            have := hc'.tendsto 0
            simp only [zero_smul, add_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          exact (hlim.eventually ((isClosed_region {i}).isOpen_compl.mem_nhds hx₀i)).mono
            fun s hs _ => hs
      obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ :=
        ((e1.and (Filter.eventually_all.mpr e2)).and eventually_mem_nhdsWithin).exists
      have hs0 : (0 : ℝ) < s := hs
      obtain ⟨i, hi⟩ := hcov _ hs1
      by_cases hiτ : i ∈ τ
      · rw [← hστeq] at hiτ
        obtain ⟨h, hh, ho⟩ := (Finset.mem_filter.mp hiτ).2
        have := hi h (rel_singleton_of ho)
        rw [inner_add_smul, mem_act.mp hh, hd h hh, ho] at this
        simp only [reduceCtorEq, ite_false, mul_one] at this
        linarith
      · exact hs2 i hiτ hi
    have hssub : σ ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨hστ, hστ'⟩
    have hunique : IsUniqueFacet (A.sublevelNerve f t) σ τ :=
      isUniqueFacet_of (hmemF τ hτne le_rfl) hστ fun ω hω hσω => hντ ω hω hσω
    -- the faces not containing `σ` form a sublevel nerve below `t*`
    have hcard : (A.sublevelNerve f t₁).faces.ncard ≤ k := by
      have hsub : (A.sublevelNerve f t₁).faces ⊂ F := by
        rw [← hdel]
        refine ⟨fun ν hν => (mem_deletion.mp hν).1, fun h => ?_⟩
        exact (mem_deletion.mp (h hσF)).2 subset_rfl
      have := Set.ncard_lt_ncard hsub (Set.toFinite _)
      omega
    have hne₁ : (A.sublevelNerve f t₁).faces.Nonempty := by
      obtain ⟨j, hjτ, hjσ⟩ := Finset.exists_of_ssubset hssub
      refine ⟨{j}, ?_⟩
      change {j} ∈ A.sublevelNerve f t₁
      rw [← hdel]
      refine mem_deletion.mpr ⟨hmemF {j} (Finset.singleton_nonempty j)
        (Finset.singleton_subset_iff.mpr hjτ), fun h => ?_⟩
      obtain ⟨i, hi⟩ := hσne
      have := Finset.mem_singleton.mp (h hi)
      exact hjσ (this ▸ hi)
    obtain ⟨v, hv⟩ := ih _ hcard hne₁
    refine ⟨v, Relation.ReflTransGen.head ⟨σ, τ, hσF, hssub, hunique, rfl⟩ ?_⟩
    rw [hdel]
    exact hv

/-- **Lemma 5.7** (Wegner), for polytopes in general position. Let the ambient polytope `K` be
bounded, let the sets `P_i ∩ K` be nonempty, and let them have no common point, so that their
nerve has at least two facets. Then for some open half-space `H = {x | ⟪f, x⟫ < t}` (`f ≠ 0`),
passing from the nerve of the sets `P_i ∩ K` to the nerve of the sets `P_i ∩ K ∩ H` is an
elementary `m`-collapse. -/
theorem lemma_5_7 (hGP : A.GP) (hb : Bornology.IsBounded (A.region ∅))
    (hne : ∀ i, (A.region {i}).Nonempty) (hsep : ¬ ∃ x, ∀ i, x ∈ A.region {i}) :
    ∃ f : E m, f ≠ 0 ∧ ∃ (t : ℝ) (σ τ : Finset (Fin n)),
      ElemDCollapse m A.nerve (A.nerveInter {x | inner ℝ f x < t}) σ τ := by
  classical
  obtain ⟨f, hf⟩ := A.exists_generic
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have heq := A.nerve_eq_sublevelNerve hr f
  obtain ⟨i₀⟩ : Nonempty (Fin n) := by
    by_contra h
    exact hsep ⟨0, fun i => (h ⟨i⟩).elim⟩
  have hFne : (A.sublevelNerve f (‖f‖ * r)).faces.Nonempty := by
    refine ⟨{i₀}, ?_⟩
    change {i₀} ∈ A.sublevelNerve f (‖f‖ * r)
    rw [← heq]
    exact mem_nerveOf.mpr ⟨Finset.singleton_nonempty i₀, hne i₀⟩
  obtain ⟨x₀, -, -, -, hστ, hτne, hντ, hge, t₁, ht₁, hdel⟩ :=
    exists_sweep_vertex hGP hb hf hFne
  rw [← heq] at hντ hdel
  set σ := A.owners x₀ with hσdef
  set τ := A.inside x₀ with hτdef
  have hτR : x₀ ∈ A.region τ := (mem_region_iff hτne).mpr fun i hi => mem_inside.mp hi
  have hmem : ∀ ν, ν.Nonempty → ν ⊆ τ → ν ∈ A.nerve := fun ν h1 h2 =>
    mem_nerveOf.mpr ⟨h1, x₀, region_antitone h2 hτR⟩
  -- `σ ≠ ∅`: otherwise every neuron lies in `τ` and `x₀` is a common point
  have hσne : σ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hσe
    refine hsep ⟨x₀, fun i => mem_inside.mp (hντ {i} ?_ ?_ (Finset.mem_singleton_self i))⟩
    · exact mem_nerveOf.mpr ⟨Finset.singleton_nonempty i, hne i⟩
    · rw [hσe]
      exact Finset.empty_subset _
  refine ⟨f, ?_, inner ℝ f x₀, σ, τ, hmem σ hσne hστ, card_owners_le hGP x₀,
    isUniqueFacet_of (hmem τ hτne le_rfl) hστ fun ω hω hσω => hντ ω hω hσω, ?_⟩
  · -- a neuron of `σ` owns an active half-space, so `0 < m` and `f ∉ span ∅ = 0`
    rintro rfl
    obtain ⟨i, hi⟩ := hσne
    obtain ⟨h, hh, -⟩ := (Finset.mem_filter.mp hi).2
    have hm : 0 < m := (Finset.card_pos.mpr ⟨h, hh⟩).trans_le (hGP x₀)
    exact hf.1 ∅ (by simpa using hm) (Submodule.zero_mem _)
  · refine SetLike.ext fun ν => ?_
    rw [mem_nerveInter, mem_deletion]
    constructor
    · rintro ⟨hν, y, hy, hyt⟩
      exact ⟨mem_nerveOf.mpr ⟨hν, y, hy⟩, fun hσν => absurd (hge ν hσν y hy) (not_le.mpr hyt)⟩
    · rintro ⟨hν, hσν⟩
      have hν' : ν ∈ deletion A.nerve σ := mem_deletion.mpr ⟨hν, hσν⟩
      rw [hdel, mem_sublevelNerve] at hν'
      obtain ⟨hne', y, hy, hyt⟩ := hν'
      exact ⟨hne', y, hy, lt_of_le_of_lt hyt ht₁⟩

/-- **The sweep**: if the ambient polytope `K` is bounded, nonempty and covered by the polytopes
`P_i` in general position, the nerve of the sets `P_i ∩ K` collapses to a point. -/
theorem paperCollapsible_nerve (hGP : A.GP) (hb : Bornology.IsBounded (A.region ∅))
    (hcov : ∀ x ∈ A.region ∅, ∃ i, x ∈ A.region {i}) (hne : (A.region ∅).Nonempty) :
    PaperCollapsible A.nerve := by
  obtain ⟨f, hf⟩ := A.exists_generic
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have heq := A.nerve_eq_sublevelNerve hr f
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := hcov x hx
  have hmem : {i} ∈ A.nerve := ⟨Finset.singleton_nonempty i, x, hi⟩
  rw [heq] at hmem ⊢
  exact paperCollapsible_sublevelNerve hGP hb hcov hf _ _ le_rfl ⟨_, hmem⟩

end HalfSpaces

end NeuralCodes
