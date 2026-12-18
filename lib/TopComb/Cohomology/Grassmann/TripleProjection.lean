module

public import TopComb.Cohomology.Grassmann.FlagPower

public section

/-!
# Projection of an orthogonal triple onto a coordinate hyperplane

On the open chart where the first line has nonzero initial coordinate, projection onto
the remaining coordinates is injective on the orthogonal complement of that line. The
other two lines therefore project to distinct lines, and the first line class is zero.
On the open set where the remaining coordinates of the first line do not all vanish,
that class itself comes from a projective space of one dimension less.
-/

noncomputable section

namespace TopComb.ProjectiveConf

open Examples Height Height.DoubleCover Set Topology Metric
open Postnikov (pull)
open scoped RealInnerProductSpace

namespace TripleProjection

variable {m n : ℕ} {X : Type} [TopologicalSpace X]

@[instance_reducible] private def signs (S : Set (RP n)) : MulAction ℤˣ ↥(projection n ⁻¹' S) where
  smul g x := ⟨g • x.val, by
    rw [Set.mem_preimage, (isQuotientCoveringMap_projection n).map_smul]
    exact x.property⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

private theorem cover (S : Set (RP n)) :
    letI := signs S
    IsQuotientCoveringMap ((projection n).restrictPreimage S) ℤˣ := by
  let := signs S
  have hp := isQuotientCoveringMap_projection n
  refine ⟨((isOpenQuotientMap_projection n).restrictPreimage S).isQuotientMap,
    ⟨fun g => ((hp.continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩,
    ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp
        (show projection n x.val = projection n y.val from congrArg Subtype.val h)
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨g, rfl⟩
      exact Subtype.ext (hp.map_smul g)
  · intro x
    obtain ⟨U, hU, hd⟩ := hp.disjoint x.val
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
    rintro g ⟨y, ⟨z, hz, rfl⟩, hy⟩
    exact hd g ⟨g • z.val, ⟨z.val, hz, rfl⟩, hy⟩

private def locus (f : C(Sphere n, Vec m)) : Set (RP n) := projection n '' {x | f x ≠ 0}

private theorem open_locus (f : C(Sphere n, Vec m)) : IsOpen (locus f) :=
  (isOpenQuotientMap_projection n).isOpenMap _ (isOpen_ne_fun f.continuous continuous_const)

private theorem nonzero {f : C(Sphere n, Vec m)} (hf : ∀ x, f (-x) = - f x)
    {x : Sphere n} (hx : projection n x ∈ locus f) : f x ≠ 0 := by
  obtain ⟨y, hy, he⟩ := hx
  rcases (projection_eq_iff _ _).mp he with rfl | rfl
  · exact hy
  · change f (-x) ≠ 0 at hy
    simpa only [hf, neg_ne_zero] using hy

private def unit (u : Vec m) (hu : u ≠ 0) : Sphere m :=
  ⟨‖u‖⁻¹ • u, by simp [norm_smul, norm_ne_zero_iff.mpr hu]⟩

private theorem projectivize (f : C(Sphere n, Vec m)) (hf : ∀ x, f (-x) = - f x)
    (a : C(X, RP n)) (ha : ∀ x, a x ∈ locus f) :
    ∃ p : C(X, RP m), pull p R 1 (rpClass m) = pull a R 1 (rpClass n) ∧
      ∀ x (u : Sphere n) (_h : projection n u = a x) (hu : f u ≠ 0),
        p x = projection m (unit (f u) hu) := by
  let S := locus f
  let E := ↥(projection n ⁻¹' S)
  let := signs S
  let π := (projection n).restrictPreimage S
  have hπ : IsQuotientCoveringMap π ℤˣ := cover S
  have hn (x : E) : f x.val ≠ 0 := nonzero hf x.property
  let F : C(E, Sphere m) := ⟨fun x => unit (f x.val) (hn x), by
    have hc : Continuous (fun x : E => f x.val) := f.continuous.comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hc).subtype_mk _⟩
  have hneg (x : E) : F ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • F x := by
    rw [TauCeti.Sphere.neg_one_smul (F x)]
    apply Subtype.ext
    change ‖f ((-1 : ℤˣ) • x.val)‖⁻¹ • f ((-1 : ℤˣ) • x.val) =
      -(‖f x.val‖⁻¹ • f x.val)
    rw [TauCeti.Sphere.neg_one_smul, hf, norm_neg, smul_neg]
  have hfac : Function.FactorsThrough ((projection m).comp F) π := by
    intro x y h
    obtain ⟨g, rfl⟩ := hπ.apply_eq_iff_mem_orbit.mp h
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp only [one_smul]
    · simp only [ContinuousMap.comp_apply, hneg, TauCeti.Sphere.neg_one_smul, projection_neg]
  let G : C(S, RP m) := hπ.toIsQuotientMap.lift ((projection m).comp F) hfac
  have hG (x : E) : G (π x) = projection m (F x) :=
    DFunLike.congr_fun (hπ.toIsQuotientMap.lift_comp _ hfac) x
  let ι := ContinuousMap.subtypeVal S
  have hclass : pull G R 1 (rpClass m) = pull ι R 1 (rpClass n) := by
    have h₁ := w₁_natural hπ (isQuotientCoveringMap_projection m) F G
      (fun x => (hG x).symm) hneg
    have h₂ := w₁_natural hπ (isQuotientCoveringMap_projection n)
      (ContinuousMap.subtypeVal (projection n ⁻¹' S)) ι (fun _ => rfl) (fun _ => rfl)
    exact h₁.trans h₂.symm
  let b : C(X, S) := ⟨fun x => ⟨a x, ha x⟩, a.continuous.subtype_mk _⟩
  refine ⟨G.comp b, ?_, ?_⟩
  · rw [Postnikov.pull_comp, hclass, ← Postnikov.pull_comp]
    rfl
  · intro x u h hu
    let v : E := ⟨u, by rw [mem_preimage, h]; exact ha x⟩
    have hv : π v = b x := Subtype.ext h
    rw [ContinuousMap.comp_apply, ← hv, hG]
    rfl

private def headMap (n : ℕ) : C(Sphere (n + 1), Vec 0) :=
  ⟨fun x => WithLp.toLp 2 (fun _ => x.val 0), (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)⟩

private def tailMap (n : ℕ) : C(Sphere (n + 1), Vec n) :=
  ⟨fun x => WithLp.toLp 2 (fun i => x.val i.succ), (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtype_val)⟩

private theorem headMap_neg (x : Sphere (n + 1)) : headMap n (-x) = -headMap n x := rfl

private theorem tailMap_neg (x : Sphere (n + 1)) : tailMap n (-x) = -tailMap n x := rfl

private theorem head_nonzero {x : Sphere (n + 1)} (hx : projection _ x ∈ locus (headMap n)) :
    x.val 0 ≠ 0 := by
  intro hz
  apply nonzero headMap_neg hx
  ext i
  exact hz

private theorem loci_cover (x : RP (n + 1)) :
    x ∈ locus (headMap n) ∨ x ∈ locus (tailMap n) := by
  obtain ⟨u, rfl⟩ := (isOpenQuotientMap_projection _).surjective x
  by_cases h : headMap n u = 0
  · right
    refine ⟨u, ?_, rfl⟩
    intro ht
    have hu : u.val = 0 := by
      ext i
      cases i using Fin.cases with
      | zero => exact congrArg (fun v : Vec 0 => v 0) h
      | succ i => exact congrArg (fun v : Vec n => v i) ht
    have hh := inner_self_sphere u
    simp [hu] at hh
  · exact Or.inl ⟨u, h, rfl⟩

private theorem tail_kernel {u : Sphere (n + 1)} (hu : u.val 0 ≠ 0)
    {v : Vec (n + 1)} (hv : ⟪u.val, v⟫ = 0)
    (ht : ∀ i : Fin (n + 1), v i.succ = 0) : v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_succ] at hv
  simp only [ht, zero_mul, Finset.sum_const_zero, add_zero] at hv
  ext i
  cases i using Fin.cases with
  | zero => exact (mul_eq_zero.mp hv).resolve_right hu
  | succ i => exact ht i

private theorem orthogonal {u v : Sphere n}
    (h : cosSq n (projection n u, projection n v) = 0) : ⟪u.val, v.val⟫ = 0 := by
  change cosSq n (proj₂ n (u,v)) = 0 at h
  rw [cosSq_proj₂] at h
  exact (pow_eq_zero_iff two_ne_zero).mp h

private theorem tail_defined {x y : RP (n + 1)}
    (hx : x ∈ locus (headMap n)) (hy : cosSq (n + 1) (x,y) = 0) :
    y ∈ locus (tailMap n) := by
  obtain ⟨u, rfl⟩ := (isOpenQuotientMap_projection _).surjective x
  obtain ⟨v, rfl⟩ := (isOpenQuotientMap_projection _).surjective y
  refine ⟨v, ?_, rfl⟩
  intro ht
  have hv := tail_kernel (head_nonzero hx) (orthogonal hy)
    (fun i => congrArg (fun w : Vec n => w i) ht)
  have he := inner_self_sphere v
  simp [hv] at he

private theorem distinct_of_ne {v w : Sphere n} (hne : v ≠ w) (hneg : v ≠ -w) :
    (projection n v, projection n w) ∈ Distinct n := by
  change cosSq n (proj₂ n (v,w)) < 1
  rw [cosSq_proj₂, sq_lt_one_iff_abs_lt_one]
  have hv := norm_eq_of_mem_sphere v
  have hw := norm_eq_of_mem_sphere w
  have hle : |⟪v.val, w.val⟫| ≤ 1 := by
    simpa only [hv, hw, mul_one] using abs_real_inner_le_norm v.val w.val
  refine hle.lt_of_ne fun h => ?_
  rcases (abs_eq zero_le_one).mp h with h | h
  · exact hne (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one hv hw).mp h))
  · apply hneg
    apply Subtype.ext
    change v.val = -w.val
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv (by rw [norm_neg, hw])).mp
      (by rw [inner_neg_right, h, neg_neg])

private theorem tail_distinct {u v w : Sphere (n + 1)}
    (hu : u.val 0 ≠ 0) (huv : ⟪u.val, v.val⟫ = 0) (huw : ⟪u.val, w.val⟫ = 0)
    (hvw : ⟪v.val, w.val⟫ = 0) (hv : tailMap n v ≠ 0) (hw : tailMap n w ≠ 0) :
    (projection n (unit (tailMap n v) hv), projection n (unit (tailMap n w) hw)) ∈
      Distinct n := by
  let r := ‖tailMap n v‖⁻¹
  have hne (t : ℝ) : r • tailMap n v ≠ t • tailMap n w := by
    intro he
    have h : r • v.val - t • w.val = 0 := by
      apply tail_kernel hu
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, huv, huw]
        ring
      · intro i
        rw [PiLp.sub_apply, sub_eq_zero]
        exact congrArg (fun p : Vec n => p i) he
    have hz := congrArg (fun z => ⟪v.val, z⟫) h
    simp only [inner_sub_right, real_inner_smul_right, inner_self_sphere, hvw, inner_zero_right,
      mul_one, mul_zero, sub_zero] at hz
    exact inv_ne_zero (norm_ne_zero_iff.mpr hv) hz
  apply distinct_of_ne
  · intro he
    exact hne _ (congrArg Subtype.val he)
  · intro he
    apply hne (-‖tailMap n w‖⁻¹)
    rw [neg_smul]
    exact congrArg Subtype.val he

private theorem rp_zero (n : ℕ) : mono (rpClass n) (n + 1) = 0 :=
  (Z2.heightLE_iff_of_cover (isQuotientCoveringMap_projection n)).mp
    (Z2.ht_le_iff.mp (Z2.ht_sphere n).le)

private theorem first_zero (a : C(X, RP (n + 1))) (ha : ∀ x, a x ∈ locus (headMap n)) :
    pull a R 1 (rpClass (n + 1)) = 0 := by
  obtain ⟨p, hp, _⟩ := projectivize _ headMap_neg a ha
  have h0 : rpClass 0 = 0 := rp_zero 0
  rw [← hp, h0, map_zero]

private theorem remaining_zero (a : C(X, RP (n + 1))) (ha : ∀ x, a x ∈ locus (tailMap n)) :
    mono (pull a R 1 (rpClass (n + 1))) (n + 1) = 0 := by
  obtain ⟨p, hp, _⟩ := projectivize _ tailMap_neg a ha
  rw [← hp, ← pull_mono, rp_zero, map_zero]

private theorem distinct_zero {s : ℕ} (hs : n + 1 = 2 ^ (s + 1))
    (p q : C(X, RP n)) (hd : ∀ x, (p x, q x) ∈ Distinct n) :
    mono (pull p R 1 (rpClass n) + pull q R 1 (rpClass n)) (n + 1 - 1) = 0 := by
  have hf : mono (flClass n) (n + 1 - 1) = 0 := by
    rw [hs]
    exact power_eq_zero_fl (by omega)
  have hz := pull_distinct_eq_zero (mono (xClass n) (n + 1 - 1))
    (by rw [pull_mono]; exact hf)
  let f : C(X, Distinct n) := ⟨fun x => ⟨(p x, q x), hd x⟩,
    (p.continuous.prodMk q.continuous).subtype_mk _⟩
  have h := congrArg (pull f R (n + 1 - 1)) hz
  rw [map_zero, ← Postnikov.pull_comp, pull_mono, xClass, map_add,
    ← Postnikov.pull_comp, ← Postnikov.pull_comp] at h
  exact h

private theorem pair_zero {s : ℕ} (hs : n + 1 = 2 ^ (s + 1))
    (a b c : C(X, RP (n + 1))) (ha : ∀ x, a x ∈ locus (headMap n))
    (hab : ∀ x, cosSq (n + 1) (a x, b x) = 0) (hac : ∀ x, cosSq (n + 1) (a x, c x) = 0)
    (hbc : ∀ x, cosSq (n + 1) (b x, c x) = 0) :
    mono (pull b R 1 (rpClass (n + 1)) + pull c R 1 (rpClass (n + 1))) (n + 1 - 1) = 0 := by
  obtain ⟨p, hp, ep⟩ := projectivize _ tailMap_neg b (fun x => tail_defined (ha x) (hab x))
  obtain ⟨q, hq, eq⟩ := projectivize _ tailMap_neg c (fun x => tail_defined (ha x) (hac x))
  rw [← hp, ← hq]
  apply distinct_zero hs
  intro x
  obtain ⟨u, hu⟩ := (isOpenQuotientMap_projection _).surjective (a x)
  obtain ⟨v, hv⟩ := (isOpenQuotientMap_projection _).surjective (b x)
  obtain ⟨w, hw⟩ := (isOpenQuotientMap_projection _).surjective (c x)
  have hv' := nonzero tailMap_neg (show projection _ v ∈ locus (tailMap n) by
    rw [hv]; exact tail_defined (ha x) (hab x))
  have hw' := nonzero tailMap_neg (show projection _ w ∈ locus (tailMap n) by
    rw [hw]; exact tail_defined (ha x) (hac x))
  rw [ep x v hv hv', eq x w hw hw']
  exact tail_distinct (head_nonzero (by rw [hu]; exact ha x))
    (orthogonal (by rw [hu, hv]; exact hab x)) (orthogonal (by rw [hu, hw]; exact hac x))
    (orthogonal (by rw [hv, hw]; exact hbc x)) hv' hw'

private theorem cover_aux {s : ℕ} (hs : n + 1 = 2 ^ (s + 1))
    (a b c : C(X, RP (n + 1)))
    (hab : ∀ x, cosSq (n + 1) (a x, b x) = 0) (hac : ∀ x, cosSq (n + 1) (a x, c x) = 0)
    (hbc : ∀ x, cosSq (n + 1) (b x, c x) = 0) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      mono (res U (pull a R 1 (rpClass (n + 1)) + pull b R 1 (rpClass (n + 1)) +
        pull c R 1 (rpClass (n + 1)))) (n + 1 - 1) = 0 ∧
      mono (res V (pull a R 1 (rpClass (n + 1)))) (n + 1) = 0 := by
  let U := a ⁻¹' locus (headMap n)
  let V := a ⁻¹' locus (tailMap n)
  refine ⟨U, V, (open_locus _).preimage a.continuous, (open_locus _).preimage a.continuous,
    Set.eq_univ_of_forall (fun x => loci_cover (a x)), ?_, ?_⟩
  · let ι := ContinuousMap.subtypeVal U
    change mono (pull ι R 1 _) _ = 0
    rw [map_add, map_add, ← Postnikov.pull_comp, ← Postnikov.pull_comp, ← Postnikov.pull_comp,
      first_zero (a.comp ι) (fun x => x.property), zero_add]
    exact pair_zero hs (a.comp ι) (b.comp ι) (c.comp ι) (fun x => x.property)
      (fun x => hab x.val) (fun x => hac x.val) (fun x => hbc x.val)
  · change mono (pull (ContinuousMap.subtypeVal V) R 1 _) _ = 0
    rw [← Postnikov.pull_comp]
    exact remaining_zero _ (fun x => x.property)

end TripleProjection

/-- For a triple of pairwise orthogonal lines, one chart lowers the dimension
of the remaining pair and the other lowers the dimension of the first line. -/
theorem triple_cover {X : Type} [TopologicalSpace X] {s : ℕ} (hs : 2 ≤ s)
    (a b c : C(X, RP (2 ^ s))) (hab : ∀ x, cosSq (2 ^ s) (a x, b x) = 0)
    (hac : ∀ x, cosSq (2 ^ s) (a x, c x) = 0) (hbc : ∀ x, cosSq (2 ^ s) (b x, c x) = 0) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      mono (res U (pull a R 1 (rpClass (2 ^ s)) + pull b R 1 (rpClass (2 ^ s)) +
        pull c R 1 (rpClass (2 ^ s)))) (2 ^ s - 1) = 0 ∧
      mono (res V (pull a R 1 (rpClass (2 ^ s)))) (2 ^ s) = 0 := by
  cases s with
  | zero => omega
  | succ s =>
    generalize he : 2 ^ (s + 1) = q at *
    cases q with
    | zero => exact (Nat.two_pow_pos _).ne he.symm |>.elim
    | succ n => exact TripleProjection.cover_aux he.symm a b c hab hac hbc

end TopComb.ProjectiveConf
