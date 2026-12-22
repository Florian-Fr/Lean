module

public import TopComb.TopObstruction.Rim
public import TopComb.TopObstruction.Cohomological
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-!
# Gluing equivariant maps on ordered faces

The extension step for Theorem 6.3 of arXiv:1502.02975. A free regular action gives every face
a canonical order once the vertex orbits are ordered. Thus an extension over one face in each
orbit determines the extensions over its translates, without permutations of the parameters.
The extensions can be required to satisfy any equivariant predicate on the ordered faces, such
as a specified value for a difference cochain.
-/

noncomputable section

open Convexity Finset AbstractSimplicialComplex

namespace TopComb.TopObstruction

open AKS

variable {ι : Type*} {k l m : ℕ} {G : Type*} [Group G] [MulAction G ι]

/-- The affine map sending vertex `i` of the standard simplex to vertex `x i`. -/
def embed (x : Fin k → ι) (p : ObSimplex k) : ι → ℝ := (p.map x).weights

theorem continuous_embed (x : Fin k → ι) : Continuous (embed x) :=
  continuous_pi fun i =>
    (StdSimplex.continuous_weights_apply ℝ i).comp (StdSimplex.continuous_map ℝ x)

theorem embed_comp (x : Fin k → ι) (a : Fin l → Fin k) (p : ObSimplex l) :
    embed (x ∘ a) p = embed x (p.map a) := by
  rw [embed, embed, StdSimplex.map_comp]

theorem embed_smul (g : G) (x : Fin k → ι) (p : ObSimplex k) :
    embed (fun i => g • x i) p = pAct g (embed x p) := by
  funext i
  change (p.map (⇑(MulAction.toPerm g) ∘ x)).weights i = (p.map x).weights (g⁻¹ • i)
  rw [StdSimplex.map_comp, StdSimplex.weights_map]
  exact Finsupp.mapDomain_equiv_apply _ _

theorem embed_injective {x : Fin k → ι} (hx : Function.Injective x) :
    Function.Injective (embed x) := fun _ _ h =>
  StdSimplex.ext (Finsupp.mapDomain_injective hx (Finsupp.ext (congrFun h)))

variable [Fintype ι]

theorem supp_embed [DecidableEq ι] {x : Fin k → ι} (hx : Function.Injective x)
    (p : ObSimplex k) : supp (embed x p) = p.weights.support.image x := by
  rw [← Finsupp.mapDomain_support_of_injective hx]
  ext i
  rw [mem_supp, Finsupp.mem_support_iff]
  rfl

theorem card_supp_embed {x : Fin k → ι} (hx : Function.Injective x)
    (p : ObSimplex k) : (supp (embed x p)).card = p.weights.support.card := by
  classical
  rw [supp_embed hx, card_image_of_injective _ hx]

theorem embed_mem_skel (K : AbstractSimplicialComplex ι) {x : Fin k → ι}
    (hx : FaceTuple (faceSet K) x) (p : ObSimplex k) (hp : p.weights.support.card ≤ m) :
    embed x p ∈ Realization (skel (faceSet K) m) := by
  classical
  have ht : ∑ i, embed x p i = 1 := (p.map x).total_of_fintype
  refine ⟨fun i => (p.map x).nonneg i, ht, ?_, (card_supp_embed hx.1 p).le.trans hp⟩
  obtain ⟨hi, c, hc, hxc⟩ := hx
  refine (K.isRelLowerSet_faces hc).2 ?_ (supp_nonempty_of_sum ht)
  rw [supp_embed hi]
  intro i h
  obtain ⟨j, -, rfl⟩ := mem_image.mp h
  exact hxc j

variable (K : AbstractSimplicialComplex ι) [Smith.IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)]

omit [Fintype ι] in
private theorem sorted_smul (g : G) {x : Fin k → ι}
    (hx : StrictMono (orbitQuotMk G ∘ x)) :
    StrictMono (orbitQuotMk G ∘ fun i => g • x i) := by
  have h : (orbitQuotMk G ∘ fun i => g • x i) = orbitQuotMk G ∘ x :=
    funext fun _ => Quotient.sound ⟨g, rfl⟩
  rwa [h]

/-- Every point in the next skeleton either belongs to the preceding one or lies in the image
of a simplex with vertices in increasing orbit order. -/
theorem mem_skel_succ_iff (p : ι → ℝ) :
    p ∈ Realization (skel (faceSet K) (m + 1)) ↔
      p ∈ Realization (skel (faceSet K) m) ∨
      ∃ x : Fin (m + 1) → ι, FaceTuple (faceSet K) x ∧
        StrictMono (orbitQuotMk G ∘ x) ∧ p ∈ Set.range (embed x) := by
  classical
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le h.2.2.2 with hlt | heq
    · exact Or.inl (mem_realization_skel_of_card h (Nat.lt_succ_iff.mp hlt))
    right
    let d := (supp p).image (orbitQuotMk G)
    have hd : d.card = m + 1 := by
      unfold d
      rw [card_image_of_injOn, heq]
      exact fun _ hi _ hj hij => eq_of_orbitQuotMk_eq K h.2.2.1 hi hj hij
    have hmem (i : Fin (m + 1)) : ∃ v ∈ supp p, orbitQuotMk G v = d.orderEmbOfFin hd i :=
      mem_image.mp (d.orderEmbOfFin_mem hd i)
    choose x hx hxo using hmem
    have hmono : StrictMono (orbitQuotMk G ∘ x) := by
      rw [show (orbitQuotMk G ∘ x) = ⇑(d.orderEmbOfFin hd) from funext hxo]
      exact (d.orderEmbOfFin hd).strictMono
    have hxi : Function.Injective x := hmono.injective.of_comp
    refine ⟨x, ⟨hxi, supp p, h.2.2.1, hx⟩, hmono, ?_⟩
    have hs : univ.image x = supp p := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hx i)) ?_
      rw [card_image_of_injective _ hxi, card_univ, Fintype.card_fin, heq]
    have ht : p ∈ Set.range (fun t : StdSimplex ℝ ι => ⇑t.weights) := by
      rw [StdSimplex.range_toFun_comp_weights]
      exact ⟨Set.mem_iInter.mpr (fun i => h.1 i), h.2.1⟩
    obtain ⟨q, rfl⟩ := ht
    have hq : q ∈ Set.range (StdSimplex.map x) := by
      apply (StdSimplex.mem_range_map_iff x q).mpr
      intro i hi
      by_contra hne
      have : i ∈ supp (⇑q.weights) := mem_supp.mpr hne
      rw [← hs] at this
      obtain ⟨j, -, hj⟩ := mem_image.mp this
      exact hi ⟨j, hj⟩
    obtain ⟨q', rfl⟩ := hq
    exact ⟨q', rfl⟩
  · rintro (h | ⟨x, hx, -, t, rfl⟩)
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.le_succ _)⟩
    · exact embed_mem_skel K hx _ (by simpa using card_le_univ t.weights.support)

private theorem unique_chart {x x' : Fin (m + 1) → ι}
    (hx : FaceTuple (faceSet K) x) (hxo : StrictMono (orbitQuotMk G ∘ x))
    (hx' : FaceTuple (faceSet K) x') (hxo' : StrictMono (orbitQuotMk G ∘ x'))
    {p p' : ObSimplex (m + 1)} (h : embed x p = embed x' p')
    (hn : embed x p ∉ Realization (skel (faceSet K) m)) : x = x' ∧ p = p' := by
  classical
  have hfull {u : Fin (m + 1) → ι} (hu : FaceTuple (faceSet K) u)
      {t : ObSimplex (m + 1)} (ht : embed u t ∉ Realization (skel (faceSet K) m)) :
      supp (embed u t) = univ.image u := by
    have hc : ¬ t.weights.support.card ≤ m := fun hh => ht (embed_mem_skel K hu t hh)
    have hu' : t.weights.support = univ := by
      rw [← card_eq_iff_eq_univ, Fintype.card_fin]
      have := card_le_univ t.weights.support
      rw [Fintype.card_fin] at this
      omega
    rw [supp_embed hu.1, hu']
  have hximg : univ.image x = univ.image x' := by
    rw [← hfull hx hn, ← hfull hx' (h ▸ hn), h]
  have hxo_eq : orbitQuotMk G ∘ x = orbitQuotMk G ∘ x' := by
    apply (hxo.range_inj_of_wellFoundedLT hxo').mp
    have hr : Set.range x = Set.range x' := by
      simpa only [coe_image, coe_univ, Set.image_univ] using
        congrArg (↑· : Finset ι → Set ι) hximg
    rw [Set.range_comp, Set.range_comp, hr]
  have hx_eq : x = x' := by
    funext i
    refine eq_of_orbitQuotMk_eq K (image_mem_of_faceTuple K hx)
      (mem_image_of_mem _ (mem_univ i)) ?_ (congrFun hxo_eq i)
    rw [hximg]
    exact mem_image_of_mem _ (mem_univ i)
  subst x'
  exact ⟨rfl, embed_injective hx.1 h⟩

variable {Y : Type*} [TopologicalSpace Y]

/-- A family of maps with the prescribed boundary values determines a single map on the next
skeleton. A point outside the preceding skeleton belongs to a unique ordered chart. -/
private theorem paste_charts (f : (ι → ℝ) → Y)
    (F : (Fin (m + 1) → ι) → C(ObSimplex (m + 1), Y))
    (hF : ∀ x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      ∀ p : ObSimplex (m + 1), p.weights.support.card ≤ m → F x p = f (embed x p)) :
    ∃ f' : (ι → ℝ) → Y, Set.EqOn f' f (Realization (skel (faceSet K) m)) ∧
      ∀ x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
        ∀ p, f' (embed x p) = F x p := by
  classical
  let A := Realization (skel (faceSet K) m)
  have h (u : ι → ℝ) : ∃ y : Y, (u ∈ A → y = f u) ∧
      ∀ x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
        ∀ p, embed x p = u → y = F x p := by
    by_cases hu : u ∈ A
    · refine ⟨f u, fun _ => rfl, ?_⟩
      rintro x hx hxo p rfl
      exact (hF x hx hxo p ((card_supp_embed hx.1 p).ge.trans hu.2.2.2)).symm
    by_cases h : ∃ x : Fin (m + 1) → ι, FaceTuple (faceSet K) x ∧
        StrictMono (orbitQuotMk G ∘ x) ∧ u ∈ Set.range (embed x)
    · obtain ⟨x, hx, hxo, p, rfl⟩ := h
      refine ⟨F x p, fun h => (hu h).elim, ?_⟩
      intro x' hx' hxo' p' he
      obtain ⟨rfl, rfl⟩ := unique_chart K hx hxo hx' hxo' he.symm hu
      rfl
    · exact ⟨f u, fun _ => rfl, fun x hx hxo p he => (h ⟨x, hx, hxo, p, he⟩).elim⟩
  choose f' hf' hF' using h
  exact ⟨f', fun _ hu => hf' _ hu, fun x hx hxo p => hF' _ x hx hxo p rfl⟩

private theorem continuousOn_paste {f f' : (ι → ℝ) → Y} (hK : FreeCx G (faceSet K))
    (hf : ContinuousOn f (Realization (skel (faceSet K) m)))
    (hprev : Set.EqOn f' f (Realization (skel (faceSet K) m)))
    (h : ∀ x : Fin (m + 1) → ι, FaceTuple (faceSet K) x →
      StrictMono (orbitQuotMk G ∘ x) →
      Continuous (f' ∘ embed x)) :
    ContinuousOn f' (Realization (skel (faceSet K) (m + 1))) := by
  classical
  let J := {x : Fin (m + 1) → ι // FaceTuple (faceSet K) x ∧ StrictMono (orbitQuotMk G ∘ x)}
  let A : Option J → Set (ι → ℝ)
    | none => Realization (skel (faceSet K) m)
    | some x => Set.range (embed x.1)
  have hU : Realization (skel (faceSet K) (m + 1)) = ⋃ i, A i := by
    ext p
    rw [mem_skel_succ_iff (G := G), Set.mem_iUnion]
    constructor
    · rintro (hp | ⟨x, hx, hxo, hp⟩)
      · exact ⟨none, hp⟩
      · exact ⟨some ⟨x, hx, hxo⟩, hp⟩
    · rintro ⟨_ | ⟨x, hx, hxo⟩, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨x, hx, hxo, hp⟩
  rw [hU]
  refine (locallyFinite_of_finite A).continuousOn_iUnion ?_ ?_
  · rintro (_ | x)
    · exact isClosed_realization_skel hK _
    · exact (isCompact_range (continuous_embed x.1)).isClosed
  · rintro (_ | x)
    · exact hf.congr hprev
    · change ContinuousOn f' (Set.range (embed x.1))
      have hc := (continuous_embed x.1).rangeFactorization
      rw [continuousOn_iff_continuous_domRestrict,
        (hc.isClosedMap.isQuotientMap hc Set.rangeFactorization_surjective).continuous_iff]
      exact h x.1 x.2.1 x.2.2

variable [MulAction G Y] [ContinuousConstSMul G Y]

/-- **Equivariant gluing on ordered simplices** (Theorem 6.3 of arXiv:1502.02975).
Let `f` be an equivariant map on the `(m − 1)`-skeleton of a free regular simplicial complex.
If it extends over each ordered `m`-simplex with property `P`, and the action preserves `P`,
then it extends equivariantly over the `m`-skeleton with property `P` on every ordered simplex. -/
theorem glue_step (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) {f : (ι → ℝ) → Y}
    (hf : ContinuousOn f (Realization (skel (faceSet K) m)))
    (he : ∀ g : G, ∀ p ∈ Realization (skel (faceSet K) m), f (pAct g p) = g • f p)
    (P : (Fin (m + 1) → ι) → C(ObSimplex (m + 1), Y) → Prop)
    (hP : ∀ (g : G) x F, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      P x F → P (fun i => g • x i) (g • F))
    (hF : ∀ x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      ∃ F, P x F ∧ ∀ p : ObSimplex (m + 1), p.weights.support.card ≤ m →
        F p = f (embed x p)) :
    ∃ f' : (ι → ℝ) → Y, ContinuousOn f' (Realization (skel (faceSet K) (m + 1))) ∧
      (∀ g : G, ∀ p ∈ Realization (skel (faceSet K) (m + 1)), f' (pAct g p) = g • f' p) ∧
      Set.EqOn f' f (Realization (skel (faceSet K) m)) ∧
      ∀ x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
        ∃ F, P x F ∧ ∀ p, f' (embed x p) = F p := by
  classical
  have hK := freeCx_faceSet K hfree
  have : Nonempty C(ObSimplex (m + 1), Y) := ⟨ContinuousMap.const _ (f 0)⟩
  choose! F₀ hP₀ hF₀ using hF
  -- Translate the extension on the representative to every ordered simplex in its orbit.
  let σ (x : Fin (m + 1) → ι) := sig G (univ.image x)
  let F (x : Fin (m + 1) → ι) := σ x • F₀ (fun i => (σ x)⁻¹ • x i)
  have hσ (g : G) (x : Fin (m + 1) → ι) (hx : FaceTuple (faceSet K) x) :
      σ (fun i => g • x i) = g * σ x := by
    have h := sig_fAct hK g (image_mem_of_faceTuple K hx)
    rw [fAct, map_eq_image, image_image] at h
    exact h
  have hFP (x : Fin (m + 1) → ι) (hx : FaceTuple (faceSet K) x)
      (hxo : StrictMono (orbitQuotMk G ∘ x)) : P x (F x) := by
    have hx' := hx.smul hK (σ x)⁻¹
    have hxo' := sorted_smul (σ x)⁻¹ hxo
    have h := hP (σ x) _ _ hx' hxo' (hP₀ _ hx' hxo')
    simp only [smul_inv_smul] at h
    exact h
  have hbd (x : Fin (m + 1) → ι) (hx : FaceTuple (faceSet K) x)
      (hxo : StrictMono (orbitQuotMk G ∘ x)) (p : ObSimplex (m + 1))
      (hp : p.weights.support.card ≤ m) : F x p = f (embed x p) := by
    unfold F
    rw [ContinuousMap.smul_apply, hF₀ _ (hx.smul hK (σ x)⁻¹) (sorted_smul _ hxo) p hp,
      embed_smul, he _ _ (embed_mem_skel K hx p hp), smul_inv_smul]
  obtain ⟨f', hprev, hchart⟩ := paste_charts K f F hbd
  refine ⟨f', continuousOn_paste K hK hf hprev ?_, ?_, hprev,
    fun x hx hxo => ⟨F x, hFP _ hx hxo, hchart x hx hxo⟩⟩
  · intro x hx hxo
    exact (F x).continuous.congr fun p => (hchart x hx hxo p).symm
  intro g u hu
  rcases (mem_skel_succ_iff (G := G) K u).mp hu with h | ⟨x, hx, hxo, p, rfl⟩
  · rw [hprev (pAct_mem_realization_skel hK g h), hprev h, he g u h]
  · rw [← embed_smul, hchart _ (hx.smul hK g) (sorted_smul _ hxo), hchart _ hx hxo]
    simp only [F, hσ g _ hx, mul_inv_rev, mul_smul, inv_smul_smul, ContinuousMap.smul_apply]

end TopComb.TopObstruction
