module

public import TopComb.Cohomology.CapSplitRepresentative

@[expose] public section

/-! # The cap-chain boundary for an open singular cover -/

noncomputable section

open CategoryTheory Limits HomologicalComplex MonoidalCategory TopCat

universe w v

namespace TopComb

private abbrev singularInclusion {X : TopCat.{w}} {A B : Set X} (h : A ⊆ B) :=
  toSSet.map (ofHom (ContinuousMap.inclusion h))

/-- The map of singular simplicial sets induced by the inclusion of a subspace. -/
abbrev singularSubtype {X : TopCat.{w}} (A : Set X) :=
  toSSet.map (ofHom (ContinuousMap.subtypeVal A))

private theorem singularInclusion_comp_singularSubtype {X : TopCat.{w}} {A B : Set X}
    (h : A ⊆ B) : singularInclusion h ≫ singularSubtype B = singularSubtype A := by
  rw [← CategoryTheory.Functor.map_comp]
  rfl

private theorem simplicialCapChain_split_pushforward
    {k : Type (max w v)} [CommRing k] {X U B W : SSet.{w}}
    (i : U ⟶ X) (b : B ⟶ U) (f : W ⟶ U)
    {R S T M N Z : ModuleCat.{max w v} k} (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N)
    (p q n : ℕ) (h : p + q = n) (φ : (X.chainComplex R).X p ⟶ M)
    (x : Z ⟶ (B.chainComplex T).X n) (w : Z ⟶ (W.chainComplex T).X n) :
    ((x ≫ (SSet.chainComplexMap b T).f n + w ≫ (SSet.chainComplexMap f T).f n) ≫
      simplicialCapChain (k := k) U u μ p q n h ((SSet.chainComplexMap i R).f p ≫ φ)) ≫
        (SSet.chainComplexMap i N).f q =
      (x ≫ (SSet.chainComplexMap (b ≫ i) T).f n + w ≫ (SSet.chainComplexMap (f ≫ i) T).f n) ≫
        simplicialCapChain (k := k) X u μ p q n h φ := by
  rw [Category.assoc, simplicialCapChain_naturality i u μ p q n h φ, ← Category.assoc,
    Preadditive.add_comp, Category.assoc, Category.assoc, SSet.chainComplexMap_f_comp,
    SSet.chainComplexMap_f_comp]

/-- For an open singular cover, capping a three-part chain with a split
cochain gives the Mayer–Vietoris connecting class from the overlap cap with
the first coboundary. The chain on the left is supported in `B ⊆ U`, the
chain on the right in `D ⊆ V ∩ A`, and `A` contains the total boundary. -/
theorem singular_mayerVietorisδ_homologyπ_of_cap_split
    {k : Type (max w v)} [CommRing k] {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (A B D : Set X) (hBU : B ⊆ U) (hDV : D ⊆ V) (hDA : D ⊆ A)
    {R S T M N Z : ModuleCat.{max w v} k}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (α β : ((toSSet.obj X).chainComplex R).X p ⟶ M)
    (hα : (SSet.chainComplexMap (singularSubtype A) R).f p ≫ α = 0)
    (hβ : (SSet.chainComplexMap (singularSubtype B) R).f p ≫ β = 0)
    (hdα : (SSet.chainComplexMap (singularSubtype B) R).f (p + 1) ≫
      ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ α = 0)
    (x : Z ⟶ ((toSSet.obj (of ↥B)).chainComplex T).X (n + 1))
    (y : Z ⟶ ((toSSet.obj (of ↥D)).chainComplex T).X (n + 1))
    (w : Z ⟶ ((toSSet.obj (of ↥(U ∩ V))).chainComplex T).X (n + 1))
    (dz : Z ⟶ ((toSSet.obj (of ↥A)).chainComplex T).X n)
    (e : Z) (z : ((toSSet.obj X).chainComplex N).cycles (q + 1)) :
    let c := x ≫ (SSet.chainComplexMap (singularSubtype B) T).f (n + 1) +
      y ≫ (SSet.chainComplexMap (singularSubtype D) T).f (n + 1) +
      w ≫ (SSet.chainComplexMap (singularSubtype (U ∩ V)) T).f (n + 1)
    let overlapCap := w ≫ simplicialCapChain (k := k) (toSSet.obj (of ↥(U ∩ V))) u μ
      (p + 1) q (n + 1) (by omega) ((SSet.chainComplexMap (singularSubtype (U ∩ V)) R).f (p + 1) ≫
        ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ α)
    c ≫ ((toSSet.obj X).chainComplex T).d (n + 1) n = dz ≫ (SSet.chainComplexMap (singularSubtype A) T).f n →
    (c ≫ simplicialCapChain (k := k) (toSSet.obj X) u μ p (q + 1) (n + 1) (by omega) (α + β)) e =
      ((toSSet.obj X).chainComplex N).iCycles (q + 1) z →
    ∃ zi : ((toSSet.obj (of ↥(U ∩ V))).chainComplex N).cycles q,
      ((toSSet.obj (of ↥(U ∩ V))).chainComplex N).iCycles q zi = -((-1 : ℤ) ^ p) • overlapCap e ∧
      TopCat.mayerVietorisδ N hU hV hUV (q + 1) q rfl
          (((toSSet.obj X).chainComplex N).homologyπ (q + 1) z) =
        ((toSSet.obj (of ↥(U ∩ V))).chainComplex N).homologyπ q zi := by
  intro c overlapCap hdz hz
  let a := singularSubtype A
  let i := singularSubtype U
  let j := singularSubtype V
  let b := singularInclusion hBU
  let d := singularInclusion hDV
  let η := singularInclusion hDA
  let f := singularInclusion (Set.inter_subset_left : U ∩ V ⊆ U)
  let g := singularInclusion (Set.inter_subset_right : U ∩ V ⊆ V)
  have hbi : b ≫ i = singularSubtype B := singularInclusion_comp_singularSubtype hBU
  have hdj : d ≫ j = singularSubtype D := singularInclusion_comp_singularSubtype hDV
  have hηa : η ≫ a = singularSubtype D := singularInclusion_comp_singularSubtype hDA
  have hfi : f ≫ i = singularSubtype (U ∩ V) := singularInclusion_comp_singularSubtype _
  have hgj : g ≫ j = singularSubtype (U ∩ V) := singularInclusion_comp_singularSubtype _
  have hi : Mono i := CategoryTheory.Functor.map_mono _ _
  change (x ≫ (SSet.chainComplexMap (singularSubtype B) T).f (n + 1) +
      y ≫ (SSet.chainComplexMap (singularSubtype D) T).f (n + 1) +
      w ≫ (SSet.chainComplexMap (singularSubtype (U ∩ V)) T).f (n + 1)) ≫
    ((toSSet.obj X).chainComplex T).d (n + 1) n = dz ≫ (SSet.chainComplexMap a T).f n at hdz
  have htotal : (x ≫ (SSet.chainComplexMap (b ≫ i) T).f (n + 1) +
      (y ≫ (SSet.chainComplexMap η T).f (n + 1)) ≫ (SSet.chainComplexMap a T).f (n + 1) +
      w ≫ (SSet.chainComplexMap (f ≫ i) T).f (n + 1)) ≫ ((toSSet.obj X).chainComplex T).d (n + 1) n =
      dz ≫ (SSet.chainComplexMap a T).f n := by
    rw [Category.assoc y, SSet.chainComplexMap_f_comp, hηa, hbi, hfi]
    exact hdz
  let xcap := (x ≫ (SSet.chainComplexMap b T).f (n + 1) +
      w ≫ (SSet.chainComplexMap f T).f (n + 1)) ≫
    simplicialCapChain (k := k) (toSSet.obj (of ↥U)) u μ p (q + 1) (n + 1) (by omega)
      ((SSet.chainComplexMap i R).f p ≫ α)
  let ycap := (y ≫ (SSet.chainComplexMap d T).f (n + 1) +
      w ≫ (SSet.chainComplexMap g T).f (n + 1)) ≫
    simplicialCapChain (k := k) (toSSet.obj (of ↥V)) u μ p (q + 1) (n + 1) (by omega)
      ((SSet.chainComplexMap j R).f p ≫ β)
  have hαD : (SSet.chainComplexMap (singularSubtype D) R).f p ≫ α = 0 := by
    rw [← hηa, ← SSet.chainComplexMap_f_comp, Category.assoc, hα, comp_zero]
  have hcap : xcap ≫ (SSet.chainComplexMap i N).f (q + 1) +
      ycap ≫ (SSet.chainComplexMap j N).f (q + 1) =
      c ≫ simplicialCapChain (k := k) (toSSet.obj X) u μ p (q + 1) (n + 1) (by omega) (α + β) := by
    dsimp only [xcap, ycap]
    rw [simplicialCapChain_split_pushforward i b f u μ p (q + 1) (n + 1) (by omega) α,
      simplicialCapChain_split_pushforward j d g u μ p (q + 1) (n + 1) (by omega) β,
      hbi, hfi, hdj, hgj]
    exact (simplicialCapChain_split_sum_of_vanishing (singularSubtype D) (singularSubtype B) u μ
      p (q + 1) (n + 1) (by omega) α β hαD hβ x y
      (w ≫ (SSet.chainComplexMap (singularSubtype (U ∩ V)) T).f (n + 1))).symm
  have hsplit :
      (SSet.chainComplexMap i N).f (q + 1) (xcap e) +
        (SSet.chainComplexMap j N).f (q + 1) (ycap e) =
      ((toSSet.obj X).chainComplex N).iCycles (q + 1) z :=
    (ConcreteCategory.congr_hom hcap e).trans hz
  have hleft : xcap ≫ ((toSSet.obj (of ↥U)).chainComplex N).d (q + 1) q =
      -((-1 : ℤ) ^ p) • (overlapCap ≫ (SSet.chainComplexMap f N).f q) := by
    have hd := simplicialCapChain_boundary_split_in_subobject (k := k) a i b f u μ p q n h α hα
      (by rw [hbi]; exact hdα) x (y ≫ (SSet.chainComplexMap η T).f (n + 1)) w dz htotal
    dsimp only [xcap, overlapCap]
    rw [Category.assoc, hd, hfi, ← Category.assoc]
  have hxd : ((toSSet.obj (of ↥U)).chainComplex N).d (q + 1) q (xcap e) =
      (SSet.chainComplexMap f N).f q (-((-1 : ℤ) ^ p) • overlapCap e) := by
    have he := ConcreteCategory.congr_hom hleft e
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, map_zsmul] using he
  exact singular_mayerVietorisδ_homologyπ_of_left_boundary N hU hV hUV q z (xcap e) (ycap e)
    (-((-1 : ℤ) ^ p) • overlapCap e) hsplit hxd

end TopComb
