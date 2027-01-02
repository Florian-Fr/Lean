import SphericalRips.RipsJoinDecLaws

/-!
# Lemma `lem:compare`: compact spaces of laws and the zero slice

Manuscript, Lemma `lem:compare`: *Let `t < r`, `m ≥ d + 1`, and `K ⊂ B_m(t)` a compact subspace
with the homotopy type of a CW complex. Suppose that for every `N ≥ m` and every `b` with
`t ≤ b < r` the inclusion `K ↪ B_N(b)` is a homotopy equivalence. Then a map `J : K → Z_r`
obtained from Lemma `lem:approx` with sufficiently small `ε` is a homotopy equivalence.*

`lem_compare`: the lemma (the hypotheses `ζ_n ≤ t` and `m ≥ d + 1` of the manuscript are not
needed). The proof follows the manuscript: a compact subset of `Z_r` lies in a finite subcomplex
`A` (vertex set `V`); its points are laws in some `B_N(b)` with `b < r` (`lawOf`); the homotopy
inverse `B_N(b) → K` gives `g : A → K`; straight segments of laws show `g ∘ J ≃ id`, and
`lem:approx` applied to `B_N(b)` itself with straight segments in `Z_r` shows `J ∘ g ≃ (A ↪ Z_r)`.
The abstract lemma `isWeakHomotopyEquivalence_of_approx` makes `J` a weak homotopy equivalence,
and Whitehead's theorem (TauCeti) applies since `Z_r` has CW type (`cwType_zSlice`).

The hypothesis `hK` is stated for the merging law spaces `lawSpace n N b` (module
`RipsJoinDecLaws`, the manuscript's `B_N(b)`), with an equivalence whose underlying map is the
inclusion itself. It is not discharged in this module: Proposition `prop:initial` is formalized
for the non-merging law spaces `BLaw` (module `RipsLawInit`), and applying `lem_compare` requires
discharging `hK` separately for `lawSpace`.
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Rips
open TopComb.FiniteProbability TopComb.Simplicial
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.JoinDec

open Law

variable {n : ℕ} {D : Set (GeoSphere n)} {r : ℝ} {h0 : 0 < r}

/-! ## Laws of points of the realization -/

/-- The law on `S^n` of a point of `|VR(D; r)|`. -/
def lawOf (μ : Realization (vrD D r h0)) : FiniteProbability (GeoSphere n) :=
  FiniteProbability.map Subtype.val
    ⟨⟨μ.1, fun d => Realization.nonneg _ μ d, Realization.sum_eq_one _ μ⟩⟩

theorem weights_lawOf (μ : Realization (vrD D r h0)) :
    (lawOf μ).weights = Finsupp.mapDomain Subtype.val μ.1 := rfl

theorem mem_support_lawOf {μ : Realization (vrD D r h0)} {x : GeoSphere n} :
    x ∈ (lawOf μ).weights.support ↔ ∃ d ∈ μ.1.support, (d : GeoSphere n) = x := by
  classical
  rw [weights_lawOf, Finsupp.mapDomain_support_of_injective Subtype.val_injective,
    Finset.mem_image]

theorem card_support_lawOf (μ : Realization (vrD D r h0)) :
    (lawOf μ).weights.support.card = μ.1.support.card := by
  classical
  rw [weights_lawOf, Finsupp.mapDomain_support_of_injective Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective]

theorem lawMean_lawOf (μ : Realization (vrD D r h0)) :
    lawMean (lawOf μ) = meanR (ED D) μ := by
  rw [lawMean, weights_lawOf, Finsupp.sum_mapDomain_index (h := fun y t => t • Eg y)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem lawOf_apply (μ : Realization (vrD D r h0)) (d : D) :
    (lawOf μ).weights d = μ.1 d := by
  rw [weights_lawOf]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective μ.1 d

/-- The law map is continuous on the points supported in a finite set. -/
theorem continuous_lawOf (V : Finset D) :
    Continuous fun μ : {μ : Realization (vrD D r h0) // μ.1.support ⊆ V} => lawOf μ.1 := by
  classical
  set V' : Finset (GeoSphere n) := V.image Subtype.val
  have hsupp : ∀ μ : {μ : Realization (vrD D r h0) // μ.1.support ⊆ V},
      (lawOf μ.1).weights.support ⊆ V' := fun μ x hx => by
    obtain ⟨d, hd, rfl⟩ := mem_support_lawOf.1 hx
    exact Finset.mem_image_of_mem _ (μ.2 hd)
  have hbound : ∀ μ ν : {μ : Realization (vrD D r h0) // μ.1.support ⊆ V},
      dist (lawOf μ.1) (lawOf ν.1) ≤ π * ∑ d ∈ V, |μ.1.1 d - ν.1.1 d| := fun μ ν => by
    refine (wasserstein1_le_mul_sum_abs _ _ (fun x _ y _ => GeoSphere.dist_le_pi x y)
      (hsupp μ) (hsupp ν)).trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_image fun a _ b _ h => Subtype.val_injective h]
    exact Finset.sum_congr rfl fun d _ => by rw [lawOf_apply, lawOf_apply]
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun μ : {μ : Realization (vrD D r h0) // μ.1.support ⊆ V} =>
      π * ∑ d ∈ V, |μ.1.1 d - μ₀.1.1 d| := by
    refine continuous_const.mul (continuous_finsetSum _ fun d _ => ?_)
    exact (((continuous_apply d).comp ((continuous_realization_coe _).comp
      continuous_subtype_val)).sub continuous_const).abs
  have hlim := hc.tendsto μ₀
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at hlim
  exact squeeze_zero (fun _ => dist_nonneg) (fun μ => hbound μ μ₀) hlim

/-! ## Straight segments in the zero slice -/

theorem segment_mem_zeroSet {ι : Type*} {K : AbstractSimplicialComplex ι} {m : ℕ}
    {E : ι → Eu m} (t : I) {x y : Realization K} (hx : x ∈ zeroSet E) (hy : y ∈ zeroSet E)
    (h : ∃ s ∈ K, x.1.support ⊆ s ∧ y.1.support ⊆ s) :
    realizationSegment t x y h ∈ zeroSet E := by
  have hx' : meanR E x = 0 := hx
  have hy' : meanR E y = 0 := hy
  show meanR E (realizationSegment t x y h) = 0
  rw [meanR_realizationSegment, hx', hy', smul_zero, smul_zero, add_zero]

/-- **Straight-line homotopies in `Z_r`.** Two maps into the zero slice with values in a common
closed simplex and supports in one finite set are homotopic. -/
theorem zslice_homotopic {P : Type*} [TopologicalSpace P] (u v : C(P, ZSl (ED D) (vrD D r h0)))
    (F : Finset D) (hu : ∀ p, (u p).1.1.support ⊆ F) (hv : ∀ p, (v p).1.1.support ⊆ F)
    (hface : ∀ p, ∃ s ∈ vrD D r h0, (u p).1.1.support ⊆ s ∧ (v p).1.1.support ⊆ s) :
    u.Homotopic v := by
  have hu' : ∀ d : D, Continuous fun p => (u p).1.1 d := fun d => (continuous_apply d).comp
    ((continuous_realization_coe _).comp (continuous_subtype_val.comp u.continuous))
  have hv' : ∀ d : D, Continuous fun p => (v p).1.1 d := fun d => (continuous_apply d).comp
    ((continuous_realization_coe _).comp (continuous_subtype_val.comp v.continuous))
  have hc : Continuous fun q : I × P =>
      realizationSegment q.1 (u q.2).1 (v q.2).1 (hface q.2) := by
    refine continuous_realization_of_support_subset F (fun q =>
      support_realizationSegment_subset _ _ _ _ (hu q.2) (hv q.2)) fun d => ?_
    have : (fun q : I × P => (realizationSegment q.1 (u q.2).1 (v q.2).1 (hface q.2)).1 d) =
        fun q => (1 - (q.1 : ℝ)) * (u q.2).1.1 d + (q.1 : ℝ) * (v q.2).1.1 d :=
      funext fun q => realizationSegment_apply _ _ _ _ d
    rw [this]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((hu' d).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul ((hv' d).comp continuous_snd))
  exact ⟨{ toFun := fun q => ⟨realizationSegment q.1 (u q.2).1 (v q.2).1 (hface q.2),
              segment_mem_zeroSet q.1 (u q.2).2 (v q.2).2 (hface q.2)⟩
           continuous_toFun := hc.subtype_mk _
           map_zero_left := fun p => Subtype.ext (realizationSegment_zero _ _ (hface p))
           map_one_left := fun p => Subtype.ext (realizationSegment_one _ _ (hface p)) }⟩


/-! ## The lemma -/

/-- A uniform bound below `r` for the distances `< r` in a finite vertex set. -/
theorem exists_face_bound (V : Finset D) :
    ∃ b < r, ∀ x ∈ V, ∀ y ∈ V, dist (x : GeoSphere n) y < r → dist (x : GeoSphere n) y ≤ b := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_slack (r := r) (V.image Subtype.val)
  exact ⟨r - δ, by linarith, fun x hx y hy hxy => by
    have := h x (Finset.mem_image_of_mem _ hx) y (Finset.mem_image_of_mem _ hy) hxy
    linarith⟩

variable (h0) in
open Classical in
/-- Points of `D` near a set of diameter at most `c` span a face of `VR(D; r)`. -/
theorem face_of_near {s₁ s₂ : Finset D} {S : Set (GeoSphere n)} {a c : ℝ}
    (hne : s₁.Nonempty) (hnear : ∀ d ∈ s₁ ∪ s₂, ∃ x ∈ S, dist (d : GeoSphere n) x < a)
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ c) (hlt : c + 2 * a ≤ r) :
    ∃ s ∈ vrD D r h0, s₁ ⊆ s ∧ s₂ ⊆ s := by
  classical
  refine ⟨s₁ ∪ s₂, ⟨hne.mono Finset.subset_union_left, fun d hd d' hd' => ?_⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩
  obtain ⟨x, hx, hdx⟩ := hnear d hd
  obtain ⟨y, hy, hdy⟩ := hnear d' hd'
  have := hS x hx y hy
  have h4 := dist_triangle4 (d : GeoSphere n) x y d'
  rw [dist_comm y (d' : GeoSphere n)] at h4
  change dist (d : GeoSphere n) d' < r
  linarith

/-- **Lemma `lem:compare`.** Let `t < r` and `K ⊆ B_m(t)` a compact space of laws of CW type such
that every inclusion `K ↪ B_N(b)`, `N ≥ m`, `t ≤ b < r`, is a homotopy equivalence. Then there
is a map `J : K → Z_r` moving the support of each law by less than `(r - t)/4` (obtained from
Lemma `lem:approx`), and it is a homotopy equivalence. -/
theorem lem_compare (hD : IsGenPos D) {t : ℝ} (htr : t < r) {m : ℕ}
    (K : Set (FiniteProbability (GeoSphere n))) (hKc : IsCompact K) [TauCeti.CWType K]
    (hKm : K ⊆ lawSpace n m t)
    (hK : ∀ N, m ≤ N → ∀ b, t ≤ b → b < r →
      ∃ e : K ≃ₕ lawSpace n N b, ∀ k, (e.toFun k).1 = k.1) :
    ∃ J : C(K, zSlice D r h0),
      (∀ k, ∀ d ∈ (J k).1.1.support, ∃ x ∈ k.1.weights.support,
        dist (d : GeoSphere n) x < (r - t) / 4) ∧
      ∃ e : K ≃ₕ zSlice D r h0, e.toFun = J := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set ε₀ := (r - t) / 8 with hε₀
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; linarith
  obtain ⟨J, WJ, hJ⟩ := lem_approx h0 hD.dense (s := t + ε₀) hε₀pos (by rw [hε₀]; linarith)
    (Kc := K) ⟨Subtype.val, continuous_subtype_val⟩ (fun k => (hKm k.2).2.1)
    (fun k x hx y hy => ((hKm k.2).2.2 x hx y hy).trans_lt (by linarith))
  refine ⟨J, fun k d hd => ?_, ?_⟩
  · obtain ⟨x, hx, hdx⟩ := (hJ k).2 d hd
    exact ⟨x, hx, by rw [hε₀] at hdx; linarith⟩
  have := cwType_zSlice hD h0
  refine ⟨(isWeakHomotopyEquivalence_of_approx J fun s hs => ?_).homotopyEquiv, rfl⟩
  obtain ⟨V₀, hV₀⟩ := exists_finset_support_subset_of_isCompact
    (hs.image (continuous_subtype_val : Continuous fun z : zSlice D r h0 => z.1))
  set V := V₀ ∪ WJ
  set A : Set (zSlice D r h0) := {z | z.1.1.support ⊆ V}
  have hfA : ∀ k, J k ∈ A := fun k => (hJ k).1.trans Finset.subset_union_right
  have hsA : s ⊆ A := fun z hz => (hV₀ z.1 ⟨z, hz, rfl⟩).trans Finset.subset_union_left
  obtain ⟨b₀, hb₀r, hb₀⟩ := exists_face_bound (r := r) V
  set b' := max b₀ (t + 4 * ε₀)
  have hb'r : b' < r := max_lt hb₀r (by rw [hε₀]; linarith)
  have htb' : t + 4 * ε₀ ≤ b' := le_max_right _ _
  set N' := V.card + m
  obtain ⟨e', he'⟩ := hK N' (by omega) b' (by linarith) hb'r
  -- the law of a point of `A`
  have hΛmem : ∀ z : A, lawOf z.1.1 ∈ lawSpace n N' b' := fun z => by
    refine ⟨?_, ?_, fun x hx y hy => ?_⟩
    · rw [card_support_lawOf]
      exact (Finset.card_le_card z.2).trans (Nat.le_add_right _ _)
    · rw [lawMean_lawOf]; exact z.1.2
    · obtain ⟨d, hd, rfl⟩ := mem_support_lawOf.1 hx
      obtain ⟨d', hd', rfl⟩ := mem_support_lawOf.1 hy
      exact (hb₀ d (z.2 hd) d' (z.2 hd') ((support_mem _ z.1.1).2 d hd d' hd')).trans
        (le_max_left _ _)
  have hAc : Continuous fun z : A => (⟨z.1.1, z.2⟩ :
      {μ : Realization (vrD D r h0) // μ.1.support ⊆ V}) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let Λ : C(A, lawSpace n N' b') :=
    ⟨fun z => ⟨lawOf z.1.1, hΛmem z⟩, ((continuous_lawOf V).comp hAc).subtype_mk _⟩
  let g : C(A, K) := e'.invFun.comp Λ
  let incl : C(A, zSlice D r h0) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨A, hfA, hsA, g, ?_, ?_⟩
  · -- `g ∘ J ≃ id`
    have hJc : Continuous fun k : K => lawOf (J k).1 :=
      (continuous_lawOf V).comp (((continuous_subtype_val.comp J.continuous)).subtype_mk
        fun k => hfA k)
    have hnearJ : ∀ k : K, ∀ x ∈ (lawOf (J k).1).weights.support,
        ∃ y ∈ k.1.weights.support, dist x y < 2 * ε₀ := fun k x hx => by
      obtain ⟨d, hd, rfl⟩ := mem_support_lawOf.1 hx
      exact (hJ k).2 d hd
    have hmixmem : ∀ (u : I) (k : K), mix u (lawOf (J k).1) k.1 ∈ lawSpace n N' b' := by
      intro u k
      refine mix_mem_lawSpace u ?_ (hKm k.2).1 ?_ (hKm k.2).2.1 fun x hx y hy => ?_
      · rw [card_support_lawOf]; exact Finset.card_le_card (hfA k)
      · rw [lawMean_lawOf]; exact (J k).2
      · have hk := (hKm k.2).2.2
        have hx' : ∃ x' ∈ k.1.weights.support, dist x x' < 2 * ε₀ := by
          rcases Finset.mem_union.1 hx with hx | hx
          · exact hnearJ k x hx
          · exact ⟨x, hx, by simpa using hε₀pos⟩
        have hy' : ∃ y' ∈ k.1.weights.support, dist y y' < 2 * ε₀ := by
          rcases Finset.mem_union.1 hy with hy | hy
          · exact hnearJ k y hy
          · exact ⟨y, hy, by simpa using hε₀pos⟩
        obtain ⟨x', hx'S, hxx'⟩ := hx'
        obtain ⟨y', hy'S, hyy'⟩ := hy'
        have := hk x' hx'S y' hy'S
        have h4 := dist_triangle4 x x' y' y
        rw [dist_comm y' y] at h4
        linarith
    have hmix : (Λ.comp (codR J A hfA)).Homotopic e'.toFun :=
      ⟨{ toFun := fun q => ⟨mix q.1 (lawOf (J q.2).1) q.2.1, hmixmem q.1 q.2⟩
         continuous_toFun := (continuous_mix.comp (continuous_fst.prodMk
           ((hJc.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_snd))))
           |>.subtype_mk _
         map_zero_left := fun k => Subtype.ext (mix_zero _ _)
         map_one_left := fun k => Subtype.ext ((mix_one _ _).trans (he' k).symm) }⟩
    have h1 := ((ContinuousMap.Homotopic.refl e'.invFun).comp hmix).trans e'.left_inv
    exact h1
  · -- `J ∘ g ≃ (A ↪ Z_r)`
    set ε₁ := (r - b') / 8 with hε₁
    have hε₁pos : 0 < ε₁ := by rw [hε₁]; linarith
    have hε₁ε₀ : 2 * ε₁ ≤ ε₀ := by rw [hε₁]; linarith
    obtain ⟨A', WA, hA'⟩ := lem_approx h0 hD.dense (s := b' + ε₁) hε₁pos
      (by rw [hε₁]; linarith) (Kc := lawSpace n N' b') ⟨Subtype.val, continuous_subtype_val⟩
      (fun q => q.2.2.1) (fun q x hx y hy => (q.2.2.2 x hx y hy).trans_lt (by linarith))
    have hi : J.Homotopic (A'.comp e'.toFun) := by
      refine zslice_homotopic J (A'.comp e'.toFun) (WJ ∪ WA)
        (fun k => (hJ k).1.trans Finset.subset_union_left)
        (fun k => (hA' _).1.trans Finset.subset_union_right) fun k => ?_
      refine face_of_near h0 (S := (k.1.weights.support : Set (GeoSphere n))) (a := 2 * ε₀)
        (c := t) ?_ (fun d hd => ?_) (fun x hx y hy => (hKm k.2).2.2 x hx y hy)
        (by rw [hε₀]; linarith)
      · exact ((vrD D r h0).isRelLowerSet_faces (support_mem _ (J k).1)).1
      · rcases Finset.mem_union.1 hd with hd | hd
        · exact (hJ k).2 d hd
        · obtain ⟨x, hx, hdx⟩ := (hA' (e'.toFun k)).2 d hd
          have hx' : x ∈ (e'.toFun k).1.weights.support := hx
          rw [he'] at hx'
          exact ⟨x, hx', by linarith⟩
    have hii : ((A'.comp e'.toFun).comp (e'.invFun.comp Λ)).Homotopic (A'.comp Λ) := by
      have := ((ContinuousMap.Homotopic.refl A').comp
        ((e'.right_inv).comp (ContinuousMap.Homotopic.refl Λ)))
      simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using this
    have hiii : (A'.comp Λ).Homotopic incl := by
      refine zslice_homotopic (A'.comp Λ) incl (WA ∪ V)
        (fun z => (hA' _).1.trans Finset.subset_union_left)
        (fun z => z.2.trans Finset.subset_union_right) fun z => ?_
      refine face_of_near h0 (S := ((lawOf z.1.1).weights.support : Set (GeoSphere n)))
        (a := 2 * ε₁) (c := b') ?_ (fun d hd => ?_) (fun x hx y hy => (hΛmem z).2.2 x hx y hy)
        (by rw [hε₁]; linarith)
      · exact ((vrD D r h0).isRelLowerSet_faces (support_mem _ (A' (Λ z)).1)).1
      · rcases Finset.mem_union.1 hd with hd | hd
        · exact (hA' (Λ z)).2 d hd
        · exact ⟨d, mem_support_lawOf.2 ⟨d, hd, rfl⟩, by simpa using hε₁pos⟩
    have h2 := (hi.comp (ContinuousMap.Homotopic.refl (e'.invFun.comp Λ))).trans (hii.trans hiii)
    exact h2


/-- **Naturality in `r`** (Lemma `lem:compare`): for `t < r ≤ r'`, two maps `K → Z_r` and
`K → Z_{r'}` moving supports by less than `(r - t)/4` and `(r' - t)/4` become homotopic in
`Z_{r'}`. In particular the equivalences of `lem_compare` commute up to homotopy with the
inclusions `Z_r → Z_{r'}`. -/
theorem lem_compare_natural {t r' : ℝ} (h0' : 0 < r') (htr : t < r) (hrr : r ≤ r')
    {K : Set (FiniteProbability (GeoSphere n))} (hKc : IsCompact K)
    (hKd : ∀ k ∈ K, ∀ x ∈ k.weights.support, ∀ y ∈ k.weights.support, dist x y ≤ t)
    (J₁ : C(K, zSlice D r h0)) (J₂ : C(K, zSlice D r' h0'))
    (h₁ : ∀ k, ∀ d ∈ (J₁ k).1.1.support, ∃ x ∈ k.1.weights.support,
      dist (d : GeoSphere n) x < (r - t) / 4)
    (h₂ : ∀ k, ∀ d ∈ (J₂ k).1.1.support, ∃ x ∈ k.1.weights.support,
      dist (d : GeoSphere n) x < (r' - t) / 4) :
    ((zMap (ED D) (vietorisRipsComplex_mono D h0 h0' hrr)).comp J₁).Homotopic J₂ := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hc₁ : Continuous fun k => ((zMap (ED D) (vietorisRipsComplex_mono D h0 h0' hrr)).comp
      J₁ k).1 := continuous_subtype_val.comp (ContinuousMap.continuous _)
  obtain ⟨W₁, hW₁⟩ := exists_finset_support_subset_of_isCompact (isCompact_range hc₁)
  obtain ⟨W₂, hW₂⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_range (continuous_subtype_val.comp J₂.continuous))
  refine zslice_homotopic _ J₂ (W₁ ∪ W₂) (fun k => (hW₁ _ (mem_range_self k)).trans
    Finset.subset_union_left) (fun k => (hW₂ _ (mem_range_self k)).trans
    Finset.subset_union_right) fun k => ?_
  refine face_of_near h0' (S := (k.1.weights.support : Set (GeoSphere n)))
    (a := (r' - t) / 4) (c := t) ?_ (fun d hd => ?_) (hKd k.1 k.2) (by linarith)
  · exact ((vietorisRipsComplex D r' h0').isRelLowerSet_faces (support_mem _ _)).1
  · rcases Finset.mem_union.1 hd with hd | hd
    · obtain ⟨x, hx, hdx⟩ := h₁ k d hd
      exact ⟨x, hx, by linarith⟩
    · exact h₂ k d hd

end SphericalRips.JoinDec
