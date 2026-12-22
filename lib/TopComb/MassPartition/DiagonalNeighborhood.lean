module

public import TopComb.MassPartition.DiagonalNerve

@[expose] public section

/-!
# Neighbourhoods of the signed diagonals

For a subcomplex `L ≤ T` on finitely many vertices, put
`h(p) = max_{σ ∉ L} min_{v ∈ σ} p v` in barycentric coordinates, taking the empty minimum to be
zero. The zero set in `|T|` is `|L|`. On sufficiently small open sublevel sets, subtracting `h(p)`
from the coordinates, clipping at zero and normalizing gives a retraction to `|L|`. The straight
homotopy to this retraction does not increase `h`.

For the triangulation of `(S^d)^k` and the union of the signed diagonals this gives a cofinal
family of `(k − 3)`-connected neighbourhoods (`exists_compact_superset_isConnBelow`), as used
in the cohomological dimension argument of arXiv:1502.02975, Section 6.
-/

noncomputable section

open Finset Classical TopologicalSpace
open scoped ContinuousMap

namespace TopComb

namespace FaceNeighborhood

open Collapse

variable {V : Type} [Fintype V] (L T : PreAbstractSimplicialComplex V)

/-- The greatest lower coordinate on a nonface of `L`, clipped at zero. -/
def height (p : V → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun σ => if σ ∈ L.faces then 0 else low σ p

theorem continuous_height : Continuous (height L) := by
  refine Continuous.finset_sup'_apply univ_nonempty fun σ _ => ?_
  split_ifs
  · exact continuous_const
  · exact continuous_low σ

theorem height_nonneg (p : V → ℝ) : 0 ≤ height L p := by
  refine le_sup'_of_le _ (mem_univ (∅ : Finset V)) ?_
  split_ifs
  · exact le_rfl
  · exact low_nonneg _ _

theorem exists_le_height {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    {σ : Finset V} (hne : σ.Nonempty) (hσ : σ ∉ L.faces) :
    ∃ v ∈ σ, p v ≤ height L p := by
  obtain ⟨v, hv, he⟩ := exists_eq_low hne hp
  refine ⟨v, hv, le_sup'_of_le _ (mem_univ σ) ?_⟩
  simp [hσ, he]

theorem height_le {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ σ : Finset V, σ.Nonempty → σ ∉ L.faces → ∃ v ∈ σ, p v ≤ a) :
    height L p ≤ a := by
  refine sup'_le _ _ fun σ _ => ?_
  split_ifs with hσ
  · exact ha
  · by_cases hne : σ.Nonempty
    · obtain ⟨v, hv, hv'⟩ := h σ hne hσ
      exact (low_le hp hv).trans hv'
    · simpa only [low, hne, ↓reduceDIte] using ha

theorem height_eq_zero {p : V → ℝ} (hp : p ∈ Realization L.faces) :
    height L p = 0 := by
  refine le_antisymm (height_le L hp.1 le_rfl fun σ hne hσ => ?_) (height_nonneg L p)
  have hn : ¬ σ ⊆ supp p := fun h => hσ ((L.isRelLowerSet_faces hp.2.2).2 h hne)
  obtain ⟨v, hv, hv'⟩ := not_subset.1 hn
  exact ⟨v, hv, (notMem_supp.1 hv').le⟩

theorem height_pos {p : V → ℝ} (hp : p ∈ Realization T.faces) (h : supp p ∉ L.faces) :
    0 < height L p := by
  obtain ⟨v, hv, hv'⟩ := exists_le_height L hp.1 (T.isRelLowerSet_faces hp.2.2).1 h
  exact (lt_of_le_of_ne (hp.1 v) (mem_supp.1 hv).symm).trans_le hv'

/-- Open sublevels where some coordinate exceeds the height, by the sum condition. -/
def tube (ε : ℝ) : Set (Realization T.faces) :=
  {p | height L p.1 < ε ∧ Fintype.card V * height L p.1 < 1}

theorem isOpen_tube (ε : ℝ) : IsOpen (tube L T ε) := by
  have hc := (continuous_height L).comp
    (continuous_subtype_val (p := fun p => p ∈ Realization T.faces))
  exact (isOpen_lt hc continuous_const).inter (isOpen_lt (continuous_const.mul hc) continuous_const)

/-- The coordinates surviving subtraction of the height. -/
def clip (p : V → ℝ) (v : V) : ℝ := max (p v - height L p) 0

theorem sum_clip_pos {ε : ℝ} (p : tube L T ε) : 0 < ∑ v, clip L p.1.1 v := by
  have h : ∃ v, height L p.1.1 < p.1.1 v := by
    by_contra! h
    have hle := sum_le_sum (s := univ) fun v _ => h v
    rw [p.1.2.2.1, sum_const, card_univ, nsmul_eq_mul] at hle
    exact p.2.2.not_ge hle
  obtain ⟨v, hv⟩ := h
  exact sum_pos' (fun _ _ => le_max_right _ _)
    ⟨v, mem_univ _, lt_max_of_lt_left (sub_pos.2 hv)⟩

/-- Normalized clipped coordinates. -/
def project (p : V → ℝ) : V → ℝ := fun v => clip L p v / ∑ w, clip L p w

theorem project_zero {p : V → ℝ} {v : V} (h : p v ≤ height L p) :
    project L p v = 0 := by
  simp only [project, clip, max_eq_right (sub_nonpos.2 h), zero_div]

theorem project_mem {ε : ℝ} (p : tube L T ε) :
    project L p.1.1 ∈ Realization L.faces := by
  have h := sum_clip_pos L T p
  have hsum : ∑ v, project L p.1.1 v = 1 := by
    simp only [project, div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ h.ne']
  refine ⟨fun _ => div_nonneg (le_max_right _ _) h.le, hsum, ?_⟩
  by_contra hσ
  obtain ⟨v, hv, hv'⟩ := exists_le_height L p.1.2.1 (AKS.supp_nonempty_of_sum hsum) hσ
  exact mem_supp.1 hv (project_zero L hv')

theorem project_eq {p : V → ℝ} (hp : p ∈ Realization L.faces) : project L p = p := by
  have hc : clip L p = p := by
    funext v
    rw [clip, height_eq_zero L hp, sub_zero, max_eq_left (hp.1 v)]
  funext v
  rw [project, hc, hp.2.1, div_one]

/-- The segment from a point to its projection to `L`. -/
def slide (t : unitInterval) (p : V → ℝ) : V → ℝ :=
  fun v => (1 - t.val) * p v + t.val * project L p v

theorem slide_mem {ε : ℝ} (t : unitInterval) (p : tube L T ε) :
    slide L t p.1.1 ∈ Realization T.faces ∧ height L (slide L t p.1.1) ≤ height L p.1.1 := by
  have hq := project_mem L T p
  have h0 : ∀ v, 0 ≤ slide L t p.1.1 v := fun v =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (p.1.2.1 v)) (mul_nonneg t.2.1 (hq.1 v))
  have h1 : ∑ v, slide L t p.1.1 v = 1 := by
    simp only [slide, sum_add_distrib, ← mul_sum, p.1.2.2.1, hq.2.1, mul_one, sub_add_cancel]
  refine ⟨⟨h0, h1, (T.isRelLowerSet_faces p.1.2.2.2).2 ?_ (AKS.supp_nonempty_of_sum h1)⟩,
    height_le L h0 (height_nonneg L _) fun σ hne hσ => ?_⟩
  · intro v hv
    rw [mem_supp] at hv ⊢
    intro he
    have hz := project_zero L (he.le.trans (height_nonneg L _))
    exact hv (by simp [slide, he, hz])
  · obtain ⟨v, hv, hv'⟩ := exists_le_height L p.1.2.1 hne hσ
    refine ⟨v, hv, ?_⟩
    rw [slide, project_zero L hv', mul_zero, add_zero]
    exact (mul_le_of_le_one_left (p.1.2.1 v) (sub_le_self _ t.2.1)).trans hv'

/-- The retraction of the open sublevel set onto the subcomplex. -/
def retract (ε : ℝ) : C(tube L T ε, Realization L.faces) where
  toFun p := ⟨_, project_mem L T p⟩
  continuous_toFun := by
    have hc : Continuous fun p : tube L T ε => p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hclip : ∀ v, Continuous fun p : tube L T ε => clip L p.1.1 v :=
      fun v => (((continuous_apply v).comp hc).sub
        ((continuous_height L).comp hc)).max continuous_const
    exact (continuous_pi fun v => (hclip v).div (continuous_finsetSum _ fun w _ => hclip w)
      fun p => (sum_clip_pos L T p).ne').subtype_mk _

variable {L T} {ε : ℝ}

theorem mem_tube (hε : 0 < ε) {p : Realization T.faces} (hp : p.1 ∈ Realization L.faces) :
    p ∈ tube L T ε := by
  change height L p.1 < ε ∧ Fintype.card V * height L p.1 < 1
  rw [height_eq_zero L hp, mul_zero]
  exact ⟨hε, zero_lt_one⟩

/-- The inclusion of the subcomplex into an open sublevel set. -/
def incl (hLT : L ≤ T) (hε : 0 < ε) : C(Realization L.faces, tube L T ε) where
  toFun p := ⟨⟨p.1, p.2.1, p.2.2.1, hLT p.2.2.2⟩, mem_tube hε p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val

/-- The straight homotopy within the open sublevel set. -/
def deformation (hLT : L ≤ T) (hε : 0 < ε) :
    (ContinuousMap.id _).Homotopy ((incl hLT hε).comp (retract L T ε)) where
  toFun a := ⟨⟨_, (slide_mem L T a.1 a.2).1⟩, by
    have h := (slide_mem L T a.1 a.2).2
    exact ⟨h.trans_lt a.2.2.1, (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_lt
      a.2.2.2⟩⟩
  continuous_toFun := by
    have ht : Continuous fun a : unitInterval × tube L T ε => a.1.val :=
      continuous_subtype_val.comp continuous_fst
    have hp : Continuous fun a : unitInterval × tube L T ε => a.2.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hq : Continuous fun a : unitInterval × tube L T ε => project L a.2.1.1 :=
      continuous_subtype_val.comp ((retract L T ε).continuous.comp continuous_snd)
    exact ((continuous_pi fun v => ((continuous_const.sub ht).mul
      ((continuous_apply v).comp hp)).add (ht.mul
        ((continuous_apply v).comp hq))).subtype_mk _).subtype_mk _
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    simp [slide]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    simp [slide, incl, retract]

/-- **A neighbourhood homotopy equivalent to a finite subcomplex**, for any positive threshold.
The inclusion is a homotopy inverse to normalized clipping. -/
def homotopyEquiv (hLT : L ≤ T) (hε : 0 < ε) : tube L T ε ≃ₕ Realization L.faces where
  toFun := retract L T ε
  invFun := incl hLT hε
  left_inv := ⟨(deformation hLT hε).symm⟩
  right_inv := by
    have : (retract L T ε).comp (incl hLT hε) = ContinuousMap.id _ :=
      ContinuousMap.ext fun p => Subtype.ext (project_eq L p.2)
    rw [this]

end FaceNeighborhood

namespace MassPartition

open FaceNeighborhood

variable {d k : ℕ}

/-- The triangulation of the product of spheres as a precomplex. -/
def triPre (d k : ℕ) : PreAbstractSimplicialComplex (Cell d k) where
  faces := tri d k
  isRelLowerSet_faces := fun {_} hC =>
    ⟨hC.1.1, fun {_} h hne => tri_of_subset hC hne h⟩

theorem lcxPre_le_triPre : lcxPre d k ≤ triPre d k := lcx_subset_tri

/-- On a finite vertex type the polyhedron of a precomplex is its space of barycentric
coordinates. -/
def polyHomeomorphRealization {V : Type} [Fintype V] (P : PreAbstractSimplicialComplex V) :
    Nerve.Poly P ≃ₜ Realization P.faces := by
  let A : AbstractSimplicialComplex V := ⊤
  have hsupp : ∀ x : A.Realization, supp (⇑x.1 : V → ℝ) = x.1.support := fun x => by
    ext v
    simp [supp]
  have hmem : ∀ x : Nerve.Poly P, (⇑x.1.1 : V → ℝ) ∈ Realization P.faces := fun x => by
    have h := coe_mem_realization A x.1
    exact ⟨h.1, h.2.1, by rw [hsupp]; exact x.2⟩
  let f : Nerve.Poly P → Realization P.faces := fun x => ⟨_, hmem x⟩
  have hc : Continuous f :=
    ((AbstractSimplicialComplex.continuous_realization_coe A).comp
      continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext (Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h)))
  have hs : Function.Surjective f := fun z => by
    obtain ⟨x, hx⟩ := mem_range_of_mem_realization A (z := z.1)
      ⟨z.2.1, z.2.2.1, (P.isRelLowerSet_faces z.2.2.2).1⟩
    have hx' : (⇑x.1 : V → ℝ) = z.1 := hx
    have hface : x.1.support ∈ P.faces := by
      rw [← hsupp, hx']
      exact z.2.2.2
    exact ⟨⟨x, hface⟩, Subtype.ext hx'⟩
  have : CompactSpace (⊤ : AbstractSimplicialComplex V).Realization :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ (Set.toFinite _)
  have : CompactSpace (Nerve.Poly P) :=
    isCompact_iff_compactSpace.1 (Nerve.isClosed_poly_top P).isCompact
  exact hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)

theorem supp_polyHomeomorphRealization {V : Type} [Fintype V] (P : PreAbstractSimplicialComplex V)
    (x : Nerve.Poly P) : supp (polyHomeomorphRealization P x).1 = x.1.1.support := by
  change supp (⇑x.1.1 : V → ℝ) = x.1.1.support
  ext v
  simp [supp]

/-- The signed diagonal subcomplex realizes the nonfree locus of the signed permutation action
on the product of spheres (arXiv:1502.02975, Section 6). -/
def diagonalHomeomorph (d k : ℕ) [NeZero k] :
    Nerve.Poly (lcxPre d k) ≃ₜ ↥((freeConfig d k)ᶜ) := by
  let e : Realization (lcx d k) ≃ₜ
      {z : Realization (tri d k) // supp z.1 ∈ lcx d k} :=
    { toFun := fun z => ⟨⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1⟩, z.2.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2.1, z.1.2.2.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine (polyHomeomorphRealization (lcxPre d k)).trans (e.trans ?_)
  exact (triHomeo d k).subtype fun z => by
    change supp z.1 ∈ lcx d k ↔ triHomeo d k z ∉ freeConfig d k
    rw [mem_freeConfig_triHomeo_iff, not_not]

/-- **Cofinal neighbourhoods of the signed diagonals** in `(S^d)^k`, for the cohomological
dimension claim of arXiv:1502.02975, Section 6. Every compact subset of the free configuration
space lies in a compact subset with `(k − 3)`-connected complement. -/
theorem exists_compact_superset_isConnBelow (hk : 2 ≤ k) (hkd : k ≤ d + 2)
    (K : Set (Fin k → Examples.Sphere d)) (hK : IsCompact K) (hKU : K ⊆ freeConfig d k) :
    ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ freeConfig d k ∧ IsConnBelow (k - 2) ↥(K'ᶜ) := by
  have : NeZero k := ⟨by omega⟩
  let e := (triHomeo d k).symm
  let L := lcxPre d k
  let T := triPre d k
  have hfree : ∀ y, y ∈ freeConfig d k ↔ supp (e y).1 ∉ L.faces := fun y => by
    change y ∈ freeConfig d k ↔ supp ((triHomeo d k).symm y).1 ∉ lcx d k
    simpa only [Homeomorph.apply_symm_apply] using
      mem_freeConfig_triHomeo_iff ((triHomeo d k).symm y)
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ε ≤ height L (e y).1 := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne
      ((continuous_height L).comp (continuous_subtype_val.comp e.continuous)).continuousOn
    exact ⟨_, height_pos L T (e y).2 ((hfree y).1 (hKU hy)), fun _ hz => hmin hz⟩
  obtain ⟨ε, hε, hle⟩ := hε
  let U := e ⁻¹' tube L T ε
  have hU : IsOpen U := (isOpen_tube L T ε).preimage e.continuous
  refine ⟨Uᶜ, hU.isClosed_compl.isCompact, fun y hy h => (hle y hy).not_gt h.1, ?_, ?_⟩
  · intro y hy
    apply (hfree y).2
    intro h
    exact hy (mem_tube (L := L) (T := T) (p := e y) hε ⟨(e y).2.1, (e y).2.2.1, h⟩)
  · rw [compl_compl]
    let eU : U ≃ₜ tube L T ε := e.subtype fun _ => Iff.rfl
    refine (IsConnBelow.homeomorph_iff eU _).2 ?_
    refine (IsConnBelow.homotopyEquiv_iff (homotopyEquiv lcxPre_le_triPre hε) _).2 ?_
    exact (IsConnBelow.homeomorph_iff (polyHomeomorphRealization L) _).1
      (isConnBelow_poly_lcx hk hkd)

end MassPartition

end TopComb
