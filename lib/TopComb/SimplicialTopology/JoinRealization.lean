module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyFinite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TopComb.Nerve.PosetProduct
public import TopComb.Spaces.QuotientJoinTopology
import TopComb.Spaces.LinearJoin
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

/-!
# The realization of the join of two simplicial complexes

The point `(x, y, t)` of `|K| × |L| × [0, 1]` determines the point of `|K * L|` with the barycentric
coordinates `t x` on the vertices of `K` and `(1 - t) y` on the vertices of `L`. This defines a
bijection from the topological join `|K| * |L|`, a quotient of `|K| × |L| × [0, 1]`, to the
realization of the simplicial join if `K` and `L` have at least one vertex. It is a homeomorphism if
the realization of one of the two complexes is locally compact, for example if every vertex of this
complex lies in finitely many simplices (`joinRealizationHomeomorph`,
`joinRealizationHomeomorphRight`, `locallyCompactSpace_realization_of_finite_faces`). No assumption
on the other complex is needed.

For the continuity one uses that the product of `|K|` with a locally compact space carries the
weak topology of the products of closed simplices. The map from `|K| × |L| × [0, 1]` is a quotient
map because the points over a closed simplex `σ * τ` are the image of the compact space
`σ × τ × [0, 1]`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, display (9.5).
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, display (2.9), for finite
  complexes.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Topology Set
open TauCeti.SetLike (Face)

namespace TopComb.SimplicialTopology

/-! ### Relabelling the vertices -/

section Relabel

variable {V V' W W' : Type*} {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
  {L : AbstractSimplicialComplex W} {L' : AbstractSimplicialComplex W'}

/-- A bijection of the vertices that identifies the faces induces a homeomorphism of the
realizations. -/
def realizationHomeomorphOfEquiv (e : V ≃ V') (h : ∀ σ : Finset V, σ.map e ∈ K' ↔ σ ∈ K) :
    K.Realization ≃ₜ K'.Realization := by
  classical
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    { toFun := e
      map_face' := fun {σ} hσ => by
        have := (h σ).2 hσ
        rwa [Finset.map_eq_image] at this }
    { toFun := e.symm
      map_face' := fun {σ} hσ => by
        refine (h _).1 ?_
        have he : (σ.image e.symm).map e.toEmbedding = σ := by ext; simp
        exact he.symm ▸ hσ }
    (DFunLike.ext _ _ fun _ => by simp) (DFunLike.ext _ _ fun _ => by simp)

/-- The homeomorphism preserves the barycentric coordinates. -/
theorem realizationHomeomorphOfEquiv_apply (e : V ≃ V')
    (h : ∀ σ : Finset V, σ.map e ∈ K' ↔ σ ∈ K) (x : K.Realization) (v : V) :
    (realizationHomeomorphOfEquiv e h x).1 (e v) = x.1 v := by
  classical
  rw [realizationHomeomorphOfEquiv,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  exact Finsupp.mapDomain_apply_of_injective e.injective _ _

theorem mem_join_relabel (e : V ≃ V') (e' : W ≃ W') (h : ∀ σ : Finset V, σ.map e ∈ K' ↔ σ ∈ K)
    (h' : ∀ σ : Finset W, σ.map e' ∈ L' ↔ σ ∈ L) (σ : Finset (V ⊕ W)) :
    σ.map (Equiv.sumCongr e e') ∈ K'.join L' ↔ σ ∈ K.join L := by
  have h1 : (σ.map (Equiv.sumCongr e e').toEmbedding).toLeft = σ.toLeft.map e.toEmbedding := by
    ext v; simp
  have h2 : (σ.map (Equiv.sumCongr e e').toEmbedding).toRight = σ.toRight.map e'.toEmbedding := by
    ext v; simp
  rw [AbstractSimplicialComplex.mem_join_iff, AbstractSimplicialComplex.mem_join_iff, h1, h2,
    Finset.map_nonempty, Finset.map_eq_empty, Finset.map_eq_empty, h, h']

/-- Bijections of the vertices of two complexes induce a homeomorphism of the realizations of the
joins. -/
def joinRelabelHomeomorph (e : V ≃ V') (e' : W ≃ W') (h : ∀ σ : Finset V, σ.map e ∈ K' ↔ σ ∈ K)
    (h' : ∀ σ : Finset W, σ.map e' ∈ L' ↔ σ ∈ L) :
    (K.join L).Realization ≃ₜ (K'.join L').Realization :=
  realizationHomeomorphOfEquiv (Equiv.sumCongr e e') (mem_join_relabel e e' h h')

end Relabel

variable {V W : Type*} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-- The barycentric coordinates `t x` on `V` and `(1 - t) y` on `W`. -/
def joinCoordinates (x : V →₀ ℝ) (y : W →₀ ℝ) (t : ℝ) : V ⊕ W →₀ ℝ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (t • x, (1 - t) • y)

@[simp] theorem joinCoordinates_inl (x : V →₀ ℝ) (y : W →₀ ℝ) (t : ℝ) (v : V) :
    joinCoordinates x y t (Sum.inl v) = t * x v := by
  simp [joinCoordinates]

@[simp] theorem joinCoordinates_inr (x : V →₀ ℝ) (y : W →₀ ℝ) (t : ℝ) (w : W) :
    joinCoordinates x y t (Sum.inr w) = (1 - t) * y w := by
  simp [joinCoordinates]

private theorem sum_split (z : V ⊕ W →₀ ℝ) :
    (z.sum fun _ r => r) =
      ((Finsupp.sumFinsuppEquivProdFinsupp z).1.sum fun _ r => r) +
        (Finsupp.sumFinsuppEquivProdFinsupp z).2.sum fun _ r => r := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp z).1.support = z.support.toLeft := by
    ext v; simp
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp z).2.support = z.support.toRight := by
    ext v; simp
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, h1, h2, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  rfl

private theorem support_joinCoordinates (x : V →₀ ℝ) (y : W →₀ ℝ) (t : ℝ) :
    (joinCoordinates x y t).support ⊆ x.support.disjSum y.support := by
  rintro (v | w) h
  · rw [Finset.inl_mem_disjSum, Finsupp.mem_support_iff]
    rw [Finsupp.mem_support_iff, joinCoordinates_inl] at h
    exact right_ne_zero_of_mul h
  · rw [Finset.inr_mem_disjSum, Finsupp.mem_support_iff]
    rw [Finsupp.mem_support_iff, joinCoordinates_inr] at h
    exact right_ne_zero_of_mul h

private theorem disjSum_mem {σ : Finset V} {τ : Finset W} (hσ : σ ∈ K) (hτ : τ ∈ L) :
    σ.disjSum τ ∈ K.join L := by
  rw [AbstractSimplicialComplex.mem_join_iff]
  refine ⟨?_, Or.inr ?_, Or.inr ?_⟩
  · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    exact ⟨Sum.inl v, Finset.inl_mem_disjSum.2 hv⟩
  · simpa using hσ
  · simpa using hτ

/-- The point of the realization of the join with the coordinates `t x` and `(1 - t) y`. -/
def joinPoint (p : K.Realization × L.Realization × unitInterval) : (K.join L).Realization :=
  ⟨joinCoordinates p.1.1 p.2.1.1 p.2.2, by
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    have hs : (joinCoordinates p.1.1 p.2.1.1 p.2.2).sum (fun _ r => r) = 1 := by
      rw [sum_split]
      simp only [joinCoordinates, Equiv.apply_symm_apply]
      rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_smul_index' (by simp)]
      simp only [smul_eq_mul, ← Finsupp.mul_sum, Realization.sum_eq_one]
      ring
    refine ⟨?_, hs, (K.join L).isRelLowerSet_faces.mem_of_le
      (disjSum_mem (support_mem K p.1) (support_mem L p.2.1)) (support_joinCoordinates _ _ _) ?_⟩
    · rintro (v | w)
      · rw [joinCoordinates_inl]
        exact mul_nonneg p.2.2.2.1 (Realization.nonneg _ _ _)
      · rw [joinCoordinates_inr]
        exact mul_nonneg (sub_nonneg.2 p.2.2.2.2) (Realization.nonneg _ _ _)
    · rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
      intro h
      rw [h] at hs
      simp at hs⟩

@[simp] theorem joinPoint_inl (x : K.Realization) (y : L.Realization) (t : unitInterval) (v : V) :
    (joinPoint (x, y, t)).1 (Sum.inl v) = t * x.1 v := joinCoordinates_inl _ _ _ _

@[simp] theorem joinPoint_inr (x : K.Realization) (y : L.Realization) (t : unitInterval) (w : W) :
    (joinPoint (x, y, t)).1 (Sum.inr w) = (1 - t) * y.1 w := joinCoordinates_inr _ _ _ _

/-- Two triples determine the same point of the realization if and only if they determine the same
point of the topological join. -/
theorem joinPoint_eq_iff {p q : K.Realization × L.Realization × unitInterval} :
    joinPoint p = joinPoint q ↔ QuotientJoin.mk p = QuotientJoin.mk q := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := q
  rw [QuotientJoin.mk_eq_mk_iff_coords]
  constructor
  · intro h
    have hl : ∀ v, (t : ℝ) * x.1 v = t' * x'.1 v := fun v => by
      rw [← joinPoint_inl x y t, h, joinPoint_inl]
    have hr : ∀ w, (1 - (t : ℝ)) * y.1 w = (1 - t') * y'.1 w := fun w => by
      rw [← joinPoint_inr x y t, h, joinPoint_inr]
    have ht : t = t' := by
      have h1 : (t : ℝ) • x.1 = (t' : ℝ) • x'.1 := Finsupp.ext fun v => by simpa using hl v
      have h2 := congrArg (fun z : V →₀ ℝ => z.sum fun _ r => r) h1
      simp only [Finsupp.sum_smul_index' (h := fun _ (r : ℝ) => r) (fun _ => rfl), smul_eq_mul,
        ← Finsupp.mul_sum, Realization.sum_eq_one, mul_one] at h2
      exact Subtype.ext h2
    subst ht
    refine ⟨rfl, fun h0 => Subtype.ext (Finsupp.ext fun v => ?_),
      fun h1 => Subtype.ext (Finsupp.ext fun w => ?_)⟩
    · exact mul_left_cancel₀ (fun h => h0 (Subtype.ext h)) (hl v)
    · exact mul_left_cancel₀ (fun h => h1 (Subtype.ext (sub_eq_zero.1 h).symm)) (hr w)
  · rintro ⟨h, hx, hy⟩
    obtain rfl : t = t' := h
    refine Subtype.ext (Finsupp.ext ?_)
    rintro (v | w)
    · rw [joinPoint_inl, joinPoint_inl]
      by_cases h0 : t = 0
      · simp [h0]
      · obtain rfl : x = x' := hx h0
        rfl
    · rw [joinPoint_inr, joinPoint_inr]
      by_cases h1 : t = 1
      · simp [h1]
      · obtain rfl : y = y' := hy h1
        rfl

/-! ### Continuity -/

private theorem continuous_simplex_apply {ι : Type*} (σ : Finset ι) (v : ι) :
    Continuous fun x : StandardSimplex σ => x.1 v :=
  (continuous_apply v).comp continuous_induced_dom

private theorem continuous_joinPoint_simplex (σ : Face K) (τ : Face L) :
    Continuous fun p : StandardSimplex σ.1 × StandardSimplex τ.1 × unitInterval =>
      joinPoint (faceInclusion K σ p.1, faceInclusion L τ p.2.1, p.2.2) := by
  refine Nerve.continuous_realization_of_support
    ⟨σ.1.disjSum τ.1, disjSum_mem σ.2 τ.2⟩ (fun p => ?_) ?_
  · refine (support_joinCoordinates _ _ _).trans (Finset.disjSum_mono ?_ ?_)
    · rw [faceInclusion_val]
      exact StandardSimplex.support_subset _
    · rw [faceInclusion_val]
      exact StandardSimplex.support_subset _
  · rintro (v | w)
    · simp only [joinPoint_inl, faceInclusion_val]
      exact (continuous_subtype_val.comp continuous_snd.snd).mul
        ((continuous_simplex_apply _ v).comp continuous_fst)
    · simp only [joinPoint_inr, faceInclusion_val]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd.snd)).mul
        ((continuous_simplex_apply _ w).comp continuous_snd.fst)

/-- The point of the realization of the join depends continuously on the triple if the realization
of `K` is locally compact. -/
theorem continuous_joinPoint [LocallyCompactSpace K.Realization] :
    Continuous
      (joinPoint : K.Realization × L.Realization × unitInterval → (K.join L).Realization) := by
  have h1 : Continuous fun q : (K.Realization × unitInterval) × L.Realization =>
      joinPoint (q.1.1, q.2, q.1.2) := by
    refine continuous_prod_iff_faceInclusion.2 fun τ => ?_
    have h2 : Continuous fun q : (StandardSimplex τ.1 × unitInterval) × K.Realization =>
        joinPoint (q.2, faceInclusion L τ q.1.1, q.1.2) := by
      refine continuous_prod_iff_faceInclusion.2 fun σ => ?_
      exact (continuous_joinPoint_simplex σ τ).comp
        (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd))
    exact h2.comp ((continuous_snd.prodMk continuous_fst.snd).prodMk continuous_fst.fst)
  exact h1.comp ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst)

theorem mem_join_sumComm (σ : Finset (V ⊕ W)) :
    σ.map (Equiv.sumComm V W) ∈ L.join K ↔ σ ∈ K.join L := by
  have h1 : (σ.map (Equiv.sumComm V W).toEmbedding).toLeft = σ.toRight := by ext v; simp
  have h2 : (σ.map (Equiv.sumComm V W).toEmbedding).toRight = σ.toLeft := by ext v; simp
  rw [AbstractSimplicialComplex.mem_join_iff, AbstractSimplicialComplex.mem_join_iff, h1, h2,
    Finset.map_nonempty, and_comm (a := _ ∨ σ.toRight ∈ L)]

/-- The realizations of `K * L` and of `L * K` are homeomorphic. -/
def joinSwapHomeomorph (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) :
    (K.join L).Realization ≃ₜ (L.join K).Realization :=
  realizationHomeomorphOfEquiv (Equiv.sumComm V W) mem_join_sumComm

/-- The point of the realization of the join depends continuously on the triple if the realization
of `L` is locally compact. -/
theorem continuous_joinPoint_right [LocallyCompactSpace L.Realization] : Continuous
    (joinPoint : K.Realization × L.Realization × unitInterval → (K.join L).Realization) := by
  have h : Continuous fun p : K.Realization × L.Realization × unitInterval =>
      (joinSwapHomeomorph L K) (joinPoint (p.2.1, p.1, unitInterval.symm p.2.2)) :=
    (joinSwapHomeomorph L K).continuous.comp (continuous_joinPoint.comp
      (continuous_snd.fst.prodMk (continuous_fst.prodMk
        (unitInterval.continuous_symm.comp continuous_snd.snd))))
  refine h.congr fun ⟨x, y, t⟩ => Subtype.ext (Finsupp.ext ?_)
  rintro (v | w)
  · rw [joinSwapHomeomorph, joinPoint_inl]
    refine (realizationHomeomorphOfEquiv_apply _ _ _ (Sum.inr v)).trans ?_
    rw [joinPoint_inr]
    simp
  · rw [joinSwapHomeomorph, joinPoint_inr]
    refine (realizationHomeomorphOfEquiv_apply _ _ _ (Sum.inl w)).trans ?_
    rw [joinPoint_inl]
    simp

/-! ### The quotient map -/

/-- Nonnegative coordinates with support in a face are a multiple of a point of the face. -/
private theorem exists_scaled {ι : Type*} {M : AbstractSimplicialComplex ι} (ρ : Face M)
    (u : ι →₀ ℝ) (h0 : ∀ v, 0 ≤ u v) (hu : u.support ⊆ ρ.1) :
    ∃ x : StandardSimplex ρ.1, (u.sum fun _ r => r) • x.1 = u := by
  classical
  by_cases h : u.support = ∅
  · obtain ⟨v₀, hv₀⟩ := (M.isRelLowerSet_faces ρ.2).1
    have hu0 : u = 0 := Finsupp.support_eq_empty.1 h
    refine ⟨⟨Finsupp.single v₀ 1, subset_convexHull ℝ _ ?_⟩, by simp [hu0]⟩
    rw [Finset.coe_image]
    exact mem_image_of_mem _ hv₀
  · have hpos : 0 < u.sum fun _ r => r := by
      refine Finset.sum_pos (fun v hv => ?_) (Finset.nonempty_iff_ne_empty.2 h)
      exact (h0 v).lt_of_ne' (Finsupp.mem_support_iff.1 hv)
    set c := u.sum fun _ r => r with hc
    refine ⟨⟨c⁻¹ • u, ?_⟩, ?_⟩
    · rw [Finset.coe_image]
      refine mem_standardSimplex_iff.2 ⟨fun v => mul_nonneg (inv_nonneg.2 hpos.le) (h0 v), ?_,
        Finsupp.support_smul.trans hu⟩
      rw [Finsupp.sum_smul_index' (by simp)]
      simp only [smul_eq_mul, ← Finsupp.mul_sum]
      exact inv_mul_cancel₀ hpos.ne'
    · change c • (c⁻¹ • u) = u
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Every point of the realization of the join over the closed simplex spanned by `σ` and `τ` is
the image of a point of `σ × τ × [0, 1]`. -/
private theorem exists_joinPoint_eq (σ : Face K) (τ : Face L) (z : (K.join L).Realization)
    (hz : z.1.support ⊆ σ.1.disjSum τ.1) :
    ∃ p : StandardSimplex σ.1 × StandardSimplex τ.1 × unitInterval,
      joinPoint (faceInclusion K σ p.1, faceInclusion L τ p.2.1, p.2.2) = z := by
  set a := (Finsupp.sumFinsuppEquivProdFinsupp z.1).1 with ha
  set b := (Finsupp.sumFinsuppEquivProdFinsupp z.1).2 with hb
  have hav : ∀ v, a v = z.1 (Sum.inl v) := fun v => by simp [ha]
  have hbv : ∀ w, b w = z.1 (Sum.inr w) := fun w => by simp [hb]
  have ha0 : ∀ v, 0 ≤ a v := fun v => hav v ▸ Realization.nonneg _ z _
  have hb0 : ∀ w, 0 ≤ b w := fun w => hbv w ▸ Realization.nonneg _ z _
  obtain ⟨x, hx⟩ := exists_scaled σ a ha0 fun v hv => by
    rw [Finsupp.mem_support_iff, hav, ← Finsupp.mem_support_iff] at hv
    exact Finset.inl_mem_disjSum.1 (hz hv)
  obtain ⟨y, hy⟩ := exists_scaled τ b hb0 fun w hw => by
    rw [Finsupp.mem_support_iff, hbv, ← Finsupp.mem_support_iff] at hw
    exact Finset.inr_mem_disjSum.1 (hz hw)
  have hsum : (a.sum fun _ r => r) + (b.sum fun _ r => r) = 1 := by
    rw [ha, hb, ← sum_split, Realization.sum_eq_one]
  have h1 : 0 ≤ a.sum fun _ r => r := Finset.sum_nonneg fun v _ => ha0 v
  have h2 : 0 ≤ b.sum fun _ r => r := Finset.sum_nonneg fun v _ => hb0 v
  refine ⟨(x, y, ⟨a.sum fun _ r => r, h1, by linarith⟩), Subtype.ext (Finsupp.ext ?_)⟩
  rintro (v | w)
  · rw [joinPoint_inl, faceInclusion_val, ← hav]
    exact DFunLike.congr_fun hx v
  · rw [joinPoint_inr, faceInclusion_val, ← hbv]
    change (1 - a.sum fun _ r => r) * y.1 w = b w
    rw [← eq_sub_of_add_eq' hsum]
    exact DFunLike.congr_fun hy w

private theorem exists_faces [Nonempty V] [Nonempty W] (ρ : Face (K.join L)) :
    ∃ (σ : Face K) (τ : Face L), ρ.1 ⊆ σ.1.disjSum τ.1 := by
  have h := AbstractSimplicialComplex.mem_join_iff.1 ρ.2
  obtain ⟨σ, hσ⟩ : ∃ σ : Face K, ρ.1.toLeft ⊆ σ.1 := by
    rcases h.2.1 with h | h
    · obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨⟨{v}, K.singleton_mem v⟩, by rw [h]; exact Finset.empty_subset _⟩
    · exact ⟨⟨_, h⟩, subset_rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Face L, ρ.1.toRight ⊆ τ.1 := by
    rcases h.2.2 with h | h
    · obtain ⟨v⟩ := ‹Nonempty W›
      exact ⟨⟨{v}, L.singleton_mem v⟩, by rw [h]; exact Finset.empty_subset _⟩
    · exact ⟨⟨_, h⟩, subset_rfl⟩
  refine ⟨σ, τ, ?_⟩
  rw [← Finset.toLeft_disjSum_toRight (u := ρ.1)]
  exact Finset.disjSum_mono hσ hτ

theorem joinPoint_surjective [Nonempty V] [Nonempty W] :
    Function.Surjective (joinPoint : K.Realization × L.Realization × unitInterval → _) := by
  intro z
  obtain ⟨σ, τ, h⟩ := exists_faces (carrier _ z)
  obtain ⟨p, hp⟩ := exists_joinPoint_eq σ τ z (by simpa using h)
  exact ⟨_, hp⟩

/-- If the point of the realization of the join depends continuously on the triple, then this map
is a quotient map. -/
theorem isQuotientMap_joinPoint [Nonempty V] [Nonempty W] (hF : Continuous
      (joinPoint : K.Realization × L.Realization × unitInterval → (K.join L).Realization)) :
    IsQuotientMap
      (joinPoint : K.Realization × L.Realization × unitInterval → (K.join L).Realization) := by
  refine isQuotientMap_iff_isClosed.2 ⟨joinPoint_surjective, fun s =>
    ⟨fun hs => hs.preimage hF, fun hs => isClosed_iff_faceInclusion.2 fun ρ => ?_⟩⟩
  obtain ⟨σ, τ, h⟩ := exists_faces ρ
  let j : StandardSimplex σ.1 × StandardSimplex τ.1 × unitInterval →
      K.Realization × L.Realization × unitInterval :=
    fun p => (faceInclusion K σ p.1, faceInclusion L τ p.2.1, p.2.2)
  have hj : Continuous j := ((continuous_faceInclusion K σ).comp continuous_fst).prodMk
    (((continuous_faceInclusion L τ).comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hc : IsClosed ((joinPoint ∘ j) '' (j ⁻¹' (joinPoint ⁻¹' s))) :=
    ((hs.preimage hj).isCompact.image (hF.comp hj)).isClosed
  have he : faceInclusion _ ρ ⁻¹' s =
      faceInclusion _ ρ ⁻¹' ((joinPoint ∘ j) '' (j ⁻¹' (joinPoint ⁻¹' s))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := exists_joinPoint_eq σ τ (faceInclusion _ ρ x) (by
        rw [faceInclusion_val]
        exact (StandardSimplex.support_subset x).trans h)
      exact ⟨p, by
        change joinPoint _ ∈ s
        rw [hp]
        exact hx, hp⟩
    · rintro ⟨p, hp, hpx⟩
      change faceInclusion _ ρ x ∈ s
      rw [← hpx]
      exact hp
  rw [he]
  exact hc.preimage (continuous_faceInclusion _ ρ)

/-! ### The homeomorphism -/

/-- The map from the topological join to the realization of the join that is induced by
`joinPoint`. -/
def joinMap (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) :
    QuotientJoin K.Realization L.Realization → (K.join L).Realization :=
  Quotient.lift (s := joinSetoid K.Realization L.Realization) joinPoint
    fun _ _ h => joinPoint_eq_iff.2 (Quotient.sound h)

theorem isHomeomorph_joinMap [Nonempty V] [Nonempty W] (hF : Continuous
      (joinPoint : K.Realization × L.Realization × unitInterval → (K.join L).Realization)) :
    IsHomeomorph (joinMap K L) := by
  have hc : Continuous (joinMap K L) := hF.quotient_lift _
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨IsQuotientMap.of_comp
    QuotientJoin.continuous_mk hc (isQuotientMap_joinPoint hF), ?_⟩
  intro z w h
  obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
  obtain ⟨q, rfl⟩ := QuotientJoin.exists_mk w
  exact joinPoint_eq_iff.1 h

/-- **The realization of a join.** If the realization of `K` is locally compact and both complexes
have a vertex, then the topological join of the realizations of `K` and `L` is homeomorphic to the
realization of the simplicial join. -/
def joinRealizationHomeomorph (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
    [LocallyCompactSpace K.Realization] [Nonempty V] [Nonempty W] :
    QuotientJoin K.Realization L.Realization ≃ₜ (K.join L).Realization :=
  (isHomeomorph_joinMap continuous_joinPoint).homeomorph

theorem joinRealizationHomeomorph_mk [LocallyCompactSpace K.Realization] [Nonempty V] [Nonempty W]
    (p : K.Realization × L.Realization × unitInterval) :
    joinRealizationHomeomorph K L (QuotientJoin.mk p) = joinPoint p := rfl

/-- The version of `joinRealizationHomeomorph` in which the realization of the second complex is
locally compact. -/
def joinRealizationHomeomorphRight (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) [LocallyCompactSpace L.Realization] [Nonempty V]
    [Nonempty W] : QuotientJoin K.Realization L.Realization ≃ₜ (K.join L).Realization :=
  (isHomeomorph_joinMap continuous_joinPoint_right).homeomorph

theorem joinRealizationHomeomorphRight_mk [LocallyCompactSpace L.Realization] [Nonempty V]
    [Nonempty W] (p : K.Realization × L.Realization × unitInterval) :
    joinRealizationHomeomorphRight K L (QuotientJoin.mk p) = joinPoint p := rfl

/-- A complex in which every vertex lies in finitely many faces has a locally compact
realization. -/
theorem locallyCompactSpace_realization_of_finite_faces (K : AbstractSimplicialComplex V)
    (h : ∀ v, {σ ∈ K.faces | v ∈ σ}.Finite) : LocallyCompactSpace K.Realization := by
  classical
  refine locallyCompactSpace_realization_of_finite_vertex_stars K fun v => ?_
  refine ((h v).biUnion fun s _ => (s.powerset.finite_toSet)).subset fun s hs => ?_
  rw [Set.mem_iUnion₂]
  have h := (PreAbstractSimplicialComplex.mem_closedStar_nonempty.1 hs).2
  exact ⟨s ∪ {v}, ⟨h, by simp⟩, by simp⟩

end TopComb.SimplicialTopology
