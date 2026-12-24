module

public import TopComb.CechBorel.OrbitSpace

@[expose] public section

/-!
# Excision in Čech–Borel cohomology

For closed invariant sets `A` and `F` of a paracompact Hausdorff `G`-space `X`, `G` finite, the
restriction `Ȟⁿ_G(A ∪ F, A; ρ) → Ȟⁿ_G(F, A ∩ F; ρ)` is an isomorphism
(`CechBorel.bijective_restrict_excision`). On the Borel nerve of a covering `𝒰` this holds for the
pair `(N(𝒰|F), N(𝒰|A) ∩ N(𝒰|F))` (`CechBorel.bijective_restrictCohomology_excision`), and every
covering has a refinement whose projection carries the faces over both `A` and `F` to faces over
`A ∩ F` (`CechBorel.exists_isBorelProjection_inter`).
-/

noncomputable section

open CategoryTheory Finset TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Tuples

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {ρ : Representation R G M} {K L K' : PreAbstractSimplicialComplex W}

/-- **Excision for complexes**: if `K = L ∪ K'` on tuples and `K'` is invariant, the restriction
`Hⁿ(K, L; ρ) → Hⁿ(K', L ∩ K'; ρ)` is an isomorphism. -/
theorem bijective_restrictCohomology_excision (hK : K' ≤ K)
    (h : ∀ {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans L w ∨ Spans K' w)
    (hinv : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K' w → Spans K' (g • w)) (n : ℕ) :
    Function.Bijective (restrictCohomology ρ hK (inf_le_left : L ⊓ K' ≤ L) n).hom := by
  classical
  have hf : ∀ n, IsIso ((restrictMap ρ hK (inf_le_left : L ⊓ K' ≤ L)).f n) := fun n => by
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun a b hab => Subtype.ext (funext fun w => ?_), fun c => ?_⟩
    · rcases h w.2 with hw | hw
      · exact (cochains_eq_zero (show cochains K L ρ n from a) hw).trans
          (cochains_eq_zero (show cochains K L ρ n from b) hw).symm
      · exact congrFun (congrArg Subtype.val hab) ⟨w.1, hw⟩
    · let c' : cochains K' (L ⊓ K') ρ n := c
      refine ⟨(⟨fun w => value c' w.1, fun g x y hxy => ?_, fun x hx => ?_⟩ : cochains K L ρ n),
        Subtype.ext (funext fun w => value_of_spans c' w.2)⟩
      · by_cases hx : Spans K' x.1
        · have hy : Spans K' y.1 := hxy ▸ hinv g hx
          change value c' y.1 = ρ g (value c' x.1)
          rw [value_of_spans c' hx, value_of_spans c' hy]
          exact cochains_smul c' g (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩) hxy
        · have hy : ¬ Spans K' y.1 := fun hy => hx (by
            have := hinv g⁻¹ hy
            rwa [hxy, inv_smul_smul] at this)
          exact (dite_eq_right hy).trans ((map_zero (ρ g)).symm.trans
            (congrArg (ρ g) (dite_eq_right hx : value c' x.1 = 0).symm))
      · by_cases hx' : Spans K' x.1
        · exact value_eq_zero c'
            (spans_iff_image_mem.2 ⟨spans_iff_image_mem.1 hx, spans_iff_image_mem.1 hx'⟩)
        · exact dite_eq_right hx'
  have : IsIso (restrictMap ρ hK (inf_le_left : L ⊓ K' ≤ L)) :=
    HomologicalComplex.Hom.isIso_of_components _
  exact (ConcreteCategory.isIso_iff_bijective _).1 (inferInstanceAs (IsIso
    (HomologicalComplex.homologyMap (restrictMap ρ hK (inf_le_left : L ⊓ K' ≤ L)) n)))

/-- **Composites of maps of vertices**, on elements. -/
theorem tupleCohomologyMap_apply_apply {W₁ W₂ : Type u} [MulAction G W₁] [MulAction G W₂]
    {K₁ L₁ : PreAbstractSimplicialComplex W₁} {K₂ L₂ : PreAbstractSimplicialComplex W₂}
    {K₃ L₃ : PreAbstractSimplicialComplex W} {f : W₁ → W₂} {f' : W₂ → W} {h : W₁ → W}
    (hf : ∀ (g : G) w, f (g • w) = MonoidHom.id G g • f w)
    (hf' : ∀ (g : G) w, f' (g • w) = MonoidHom.id G g • f' w)
    (hh : ∀ (g : G) w, h (g • w) = MonoidHom.id G g • h w) (hK : Carries f K₁ K₂)
    (hL : Carries f L₁ L₂) (hK' : Carries f' K₂ K₃) (hL' : Carries f' L₂ L₃)
    (hhK : Carries h K₁ K₃) (hhL : Carries h L₁ L₃) (hfh : f' ∘ f = h) (n : ℕ)
    (y : tupleCohomology K₃ L₃ ρ n) :
    (tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) f hf hK hL LinearMap.id
      (fun _ _ => rfl) n).hom ((tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) f' hf' hK'
        hL' LinearMap.id (fun _ _ => rfl) n).hom y) =
      (tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) h hh hhK hhL LinearMap.id
        (fun _ _ => rfl) n).hom y :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (tupleCohomologyMap_comp_eq hf hf' hh hK hL hK'
    hL' hhK hhL (contiguous_of_eq hfh (hK'.comp hK)) (contiguous_of_eq hfh (hL'.comp hL)) n)) y

end Tuples

section Coverings

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A F : Set X}

omit [TopologicalSpace X] in
theorem smul_eq_of_forall_smul_subset (hA : ∀ g : G, g • A ⊆ A) (g : G) : g • A = A :=
  (hA g).antisymm fun x hx =>
    ⟨g⁻¹ • x, hA g⁻¹ (Set.smul_mem_smul_set hx), smul_inv_smul g x⟩

/-- **The covering by the members that meet `A ∩ F` and the members cut to the complement of `A`
or of `F`**, for closed invariant `A` and `F`. -/
def cutCovering (𝒱 : GCovering G X) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) (hF : IsClosed F)
    (hF' : ∀ g : G, g • F ⊆ F) : GCovering G X where
  sets := {S | ∃ V ∈ 𝒱.sets, (S = V ∧ (V ∩ (A ∩ F)).Nonempty) ∨ S = V ∩ Aᶜ ∨ S = V ∩ Fᶜ}
  isOpen := by
    rintro _ ⟨V, hV, ⟨rfl, -⟩ | rfl | rfl⟩
    exacts [𝒱.isOpen _ hV, (𝒱.isOpen V hV).inter hA.isOpen_compl,
      (𝒱.isOpen V hV).inter hF.isOpen_compl]
  sUnion_eq := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨V, hV, hx⟩ := 𝒱.exists_mem x
    by_cases hxA : x ∈ A
    · by_cases hxF : x ∈ F
      · exact ⟨V, ⟨V, hV, Or.inl ⟨rfl, x, hx, hxA, hxF⟩⟩, hx⟩
      · exact ⟨_, ⟨V, hV, Or.inr (Or.inr rfl)⟩, hx, hxF⟩
    · exact ⟨_, ⟨V, hV, Or.inr (Or.inl rfl)⟩, hx, hxA⟩
  smul_mem := by
    rintro g _ ⟨V, hV, ⟨rfl, x, hx, hxA, hxF⟩ | rfl | rfl⟩
    · exact ⟨_, 𝒱.smul_mem g _ hV, Or.inl ⟨rfl, g • x, Set.smul_mem_smul_set hx,
        hA' g (Set.smul_mem_smul_set hxA), hF' g (Set.smul_mem_smul_set hxF)⟩⟩
    · exact ⟨_, 𝒱.smul_mem g _ hV, Or.inr (Or.inl (by
        rw [Set.smul_set_inter, Set.smul_set_compl, smul_eq_of_forall_smul_subset hA']))⟩
    · exact ⟨_, 𝒱.smul_mem g _ hV, Or.inr (Or.inr (by
        rw [Set.smul_set_inter, Set.smul_set_compl, smul_eq_of_forall_smul_subset hF']))⟩
  eq_of_inter := by
    rintro g _ ⟨V, hV, ⟨rfl, -⟩ | rfl | rfl⟩ hg
    · exact 𝒱.eq_of_inter g _ hV hg
    all_goals
      rw [Set.smul_set_inter] at hg ⊢
      rw [𝒱.eq_of_inter g V hV (hg.mono (Set.inter_subset_inter Set.inter_subset_left
        Set.inter_subset_left)), Set.smul_set_compl, smul_eq_of_forall_smul_subset (by assumption)]

/-- **Refinements for excision**: every covering `𝒰` has a refinement `𝒱` with a projection that
carries the faces of the Borel nerve over both `A` and `F` to faces over `A ∩ F`. -/
theorem exists_isBorelProjection_inter [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) (hF : IsClosed F)
    (hF' : ∀ g : G, g • F ⊆ F) (𝒰 : GCovering G X) : ∃ 𝒱 : GCovering G X, 𝒱.Refines 𝒰 ∧
      ∃ r : 𝒱.Vertex → 𝒰.Vertex, IsBorelProjection (MonoidHom.id G) id 𝒱 𝒰 r ∧
        Carries (Prod.map r (MonoidHom.id G)) (borelNerve 𝒱 A ⊓ borelNerve 𝒱 F)
          (borelNerve 𝒰 (A ∩ F)) := by
  classical
  obtain ⟨𝒱₀, p, -, -, ⟨h₀, -⟩, hp, hpe⟩ := exists_isStarRefinement 𝒰
  have h₁ : (cutCovering 𝒱₀ hA hA' hF hF').Refines 𝒱₀ := by
    rintro _ ⟨V, hV, ⟨rfl, -⟩ | rfl | rfl⟩
    exacts [⟨_, hV, subset_rfl⟩, ⟨V, hV, Set.inter_subset_left⟩, ⟨V, hV, Set.inter_subset_left⟩]
  have hq := isBorelProjection_projection h₁
  have hr := (⟨hp.isProjection, hpe⟩ : IsBorelProjection (MonoidHom.id G) id 𝒱₀ 𝒰 p).comp hq
  refine ⟨_, h₁.trans h₀, _, hr, fun s hs => ?_⟩
  obtain ⟨⟨⟨w₀, hw₀⟩, a, haA, ha⟩, -, f, hfF, hf⟩ := hs
  obtain ⟨b, hb, hbAF⟩ : (w₀.1.val ∩ (A ∩ F)).Nonempty := by
    obtain ⟨V, -, ⟨hV, h⟩ | hV | hV⟩ := w₀.1.mem
    · exact hV ▸ h
    · have h := ha w₀ hw₀
      rw [hV] at h
      exact absurd haA h.2
    · have h := hf w₀ hw₀
      rw [hV] at h
      exact absurd hfF h.2
  refine ⟨s.image _, ⟨Finset.Nonempty.image ⟨w₀, hw₀⟩ _, b, hbAF, fun w hw => ?_⟩,
    fun w hw => mem_image_of_mem _ hw⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  exact hp (h₁.projection v.1) (h₁.projection w₀.1) ⟨a, hq.isProjectionAlong _ (ha w₀ hw₀),
    hq.isProjectionAlong _ (ha v hv)⟩ (hq.isProjectionAlong _ hb)

variable {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- **Excision**: for closed invariant sets `A` and `F` of a paracompact Hausdorff `G`-space, `G`
finite, the restriction `Ȟⁿ_G(A ∪ F, A; ρ) → Ȟⁿ_G(F, A ∩ F; ρ)` is an isomorphism. -/
theorem bijective_restrict_excision [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) (hF : IsClosed F)
    (hF' : ∀ g : G, g • F ⊆ F) (ρ : Representation R G M) (n : ℕ) : Function.Bijective
      (cohomologyInRestrict ρ n (Set.subset_union_right : F ⊆ A ∪ F)
        (Set.inter_subset_left : A ∩ F ⊆ A)).hom := by
  have hbij := fun 𝒱 : GCovering G X => bijective_restrictCohomology_excision (ρ := ρ)
    (K := borelNerve 𝒱 (A ∪ F)) (L := borelNerve 𝒱 A) (borelNerve_mono 𝒱 Set.subset_union_right)
    (fun h => by
      obtain ⟨x, hx | hx, h⟩ := spans_borelNerve.1 h
      exacts [Or.inl (spans_borelNerve.2 ⟨x, hx, h⟩), Or.inr (spans_borelNerve.2 ⟨x, hx, h⟩)])
    (fun g _ _ => spans_borelNerve_smul hF' g) n
  have hres := fun (𝒰 : GCovering G X) z => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_restrict (ρ := ρ) (n := n) (Set.subset_union_right : F ⊆ A ∪ F)
      (Set.inter_subset_left : A ∩ F ⊆ A) 𝒰)) z
  have hle := fun 𝒱 : GCovering G X =>
    (le_inf (borelNerve_mono 𝒱 Set.inter_subset_left) (borelNerve_mono 𝒱 Set.inter_subset_right) :
      borelNerve 𝒱 (A ∩ F) ≤ borelNerve 𝒱 A ⊓ borelNerve 𝒱 F)
  have hid : ∀ (𝒱 : GCovering G X) (g : G) (w : 𝒱.Vertex × G),
      id (g • w) = MonoidHom.id G g • id w := fun _ _ _ => rfl
  have hu := fun 𝒱 : GCovering G X =>
    Carries.id_of_le (borelNerve_mono 𝒱 (Set.subset_union_right : F ⊆ A ∪ F))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨𝒰₀, z₀, rfl⟩ := exists_toCohomologyIn_eq x
    obtain ⟨𝒰, h𝒰, hz⟩ := exists_refines_nerveMap_eq_zero _ ((hres 𝒰₀ z₀).symm.trans hx)
    have hq := isBorelProjection_projection h𝒰
    obtain ⟨𝒱, h𝒱, r, hr, hrc⟩ := exists_isBorelProjection_inter hA hA' hF hF' 𝒰
    refine (toCohomologyIn_nerveMap (h𝒱.trans h𝒰) (hq.comp hr) n z₀).symm.trans ?_
    refine (congrArg _ ((hbij 𝒱).1 (Eq.trans ?_ (map_zero _).symm))).trans (map_zero _)
    have hs := hq.comp hr
    have hsK : Carries _ (borelNerve 𝒱 F) (borelNerve 𝒰₀ (A ∪ F)) :=
      hs.carries (A' := A ∪ F) Set.subset_union_right
    have hsA : Carries _ (borelNerve 𝒱 A) (borelNerve 𝒰₀ A) := hs.carries (subset_refl A)
    have hsL := hsA.comp (Carries.id_of_le (inf_le_left : _ ⊓ borelNerve 𝒱 F ≤ _))
    have hqK : Carries _ (borelNerve 𝒰 F) (borelNerve 𝒰₀ (A ∪ F)) :=
      hq.carries (A' := A ∪ F) Set.subset_union_right
    have hqL : Carries _ (borelNerve 𝒰 (A ∩ F)) (borelNerve 𝒰₀ A) :=
      hq.carries (A' := A) Set.inter_subset_left
    have e₁ := tupleCohomologyMap_apply_apply (ρ := ρ) (hid 𝒱) hs.map_borelVertex_smul
      hs.map_borelVertex_smul (hu 𝒱) (Carries.id_of_le inf_le_left)
      (hs.carries (A' := A ∪ F) (subset_refl _)) hsA hsK hsL rfl n z₀
    have e₂ := tupleCohomologyMap_apply_apply (ρ := ρ) hq.map_borelVertex_smul (hid 𝒰₀)
      hq.map_borelVertex_smul (hq.carries (subset_refl F)) (hq.carries (subset_refl (A ∩ F)))
      (hu 𝒰₀) (Carries.id_of_le (borelNerve_mono 𝒰₀ Set.inter_subset_left)) hqK hqL rfl n z₀
    have e₃ := tupleCohomologyMap_apply_apply (ρ := ρ) hr.map_borelVertex_smul
      hq.map_borelVertex_smul hs.map_borelVertex_smul (hr.carries (subset_refl F)) hrc hqK hqL
      hsK hsL rfl n z₀
    exact e₁.trans (e₃.symm.trans ((congrArg _ (e₂.symm.trans hz)).trans (map_zero _)))
  · obtain ⟨𝒰, w, rfl⟩ := exists_toCohomologyIn_eq y
    obtain ⟨𝒱, h𝒱, r, hr, hrc⟩ := exists_isBorelProjection_inter hA hA' hF hF' 𝒰
    obtain ⟨z, hz⟩ := (hbij 𝒱).2 ((tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) _
      hr.map_borelVertex_smul (hr.carries (subset_refl F)) hrc LinearMap.id
      (fun _ _ => rfl) n).hom w)
    refine ⟨(toCohomologyIn (A ∪ F) A ρ n 𝒱).hom z, (hres 𝒱 z).trans
      (Eq.trans (congrArg (toCohomologyIn F (A ∩ F) ρ n 𝒱).hom ?_)
        (toCohomologyIn_nerveMap h𝒱 hr n w))⟩
    have hi := Carries.id_of_le (le_refl (borelNerve 𝒱 F))
    refine (tupleCohomologyMap_apply_apply (ρ := ρ) (hid 𝒱) (hid 𝒱) (hid 𝒱) hi
      (Carries.id_of_le (hle 𝒱)) (hu 𝒱) (Carries.id_of_le inf_le_left) (hu 𝒱)
      (Carries.id_of_le (borelNerve_mono 𝒱 Set.inter_subset_left)) rfl n z).symm.trans ?_
    exact (congrArg _ hz).trans (tupleCohomologyMap_apply_apply (ρ := ρ) (hid 𝒱)
      hr.map_borelVertex_smul hr.map_borelVertex_smul hi (Carries.id_of_le (hle 𝒱))
      (hr.carries (subset_refl F)) hrc (hr.carries subset_rfl) (hr.carries subset_rfl) rfl n w)

end Coverings

end TopComb.CechBorel
