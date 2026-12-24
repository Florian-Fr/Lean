module

public import TopComb.Homotopy.FiniteGeneration.CechResolution
public import TopComb.Homotopy.FiniteGeneration.PathFiber
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration
public import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# The homology of the homotopy fibre of a map and of its source

Let `g : Z → Y` be a map to a path-connected space, `y` a point of `Y` and `r : E → Z` the
homotopy fibre of `g` over `y`. The composite `g ∘ r` is null-homotopic, so the fibre products
`E ×_Z ⋯ ×_Z E` are homotopy equivalent to `E × ΩY × ⋯ × ΩY`. They resolve the singular chains of
`Z` (`TopComb.cechResolution`), which compares the homology of `E`, of `ΩY` and of `Z`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex TauCeti
open scoped unitInterval Topology.Homotopy Simplicial

namespace TopComb

variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] (g : C(Z, Y)) (y : Y)

/-- The projection of the homotopy fibre of `g` over `y` to the source of `g`. -/
abbrev pathFiberProj : TopCat.of (MappingPathFiber g y) ⟶ TopCat.of Z :=
  TopCat.ofHom (MappingPathFiber.proj g y)

/-- The `p`-simplices `E ×_Z ⋯ ×_Z E` of the Čech nerve of the homotopy fibre `E → Z`. -/
noncomputable abbrev pathFiberNerve (p : ℕ) : TopCat.{0} :=
  (Arrow.mk (pathFiberProj g y)).cechNerve _⦋p⦌

/-- The projection of the fibre products to the base. -/
noncomputable abbrev pathFiberNerveBase (p : ℕ) : pathFiberNerve g y p ⟶ TopCat.of Z :=
  WidePullback.base _

/-- The projections of the fibre products to the factors. -/
noncomputable abbrev pathFiberNerveπ (p : ℕ) (i : Fin (p + 1)) :
    pathFiberNerve g y p ⟶ TopCat.of (MappingPathFiber g y) :=
  WidePullback.π (fun _ : Fin (p + 1) ↦ pathFiberProj g y) i

variable {g y} in
theorem pathFiberNerveπ_base {p : ℕ} (i : Fin (p + 1)) (w : pathFiberNerve g y p) :
    (pathFiberNerveπ g y p i w).val.1 = pathFiberNerveBase g y p w :=
  (MappingPathFiber.proj_apply g y _).symm.trans
    (ConcreteCategory.congr_hom
      (WidePullback.π_arrow (fun _ : Fin (p + 1) ↦ pathFiberProj g y) i) w)

/-- The composite of the homotopy fibre with `g` is null-homotopic, by the evaluation of paths;
likewise for the fibre products. -/
noncomputable def pathFiberNerveNullhomotopy (p : ℕ) :
    (g.comp (pathFiberNerveBase g y p).hom).Homotopy (ContinuousMap.const _ y) where
  toFun x := (pathFiberNerveπ g y p 0 x.2).val.2 x.1
  continuous_toFun := by
    have h : Continuous fun w : pathFiberNerve g y p ↦ (pathFiberNerveπ g y p 0 w).val.2 :=
      (continuous_snd.comp continuous_subtype_val).comp (pathFiberNerveπ g y p 0).hom.continuous
    exact (h.comp continuous_snd).eval continuous_fst
  map_zero_left w := (pathFiberNerveπ g y p 0 w).2.1.trans
    (congrArg g (pathFiberNerveπ_base 0 w))
  map_one_left w := (pathFiberNerveπ g y p 0 w).2.2

/-- The projection forgetting the first factor. -/
noncomputable abbrev pathFiberNerveTail (p : ℕ) :
    pathFiberNerve g y (p + 1) ⟶ pathFiberNerve g y p :=
  (Arrow.mk (pathFiberProj g y)).cechNerve.δ 0

theorem pathFiberNerveTail_π (p : ℕ) (i : Fin (p + 1)) :
    pathFiberNerveTail g y p ≫ pathFiberNerveπ g y p i = pathFiberNerveπ g y (p + 1) i.succ :=
  WidePullback.lift_π _ _ _ _ _

theorem pathFiberNerveTail_base (p : ℕ) :
    pathFiberNerveTail g y p ≫ pathFiberNerveBase g y p = pathFiberNerveBase g y (p + 1) :=
  WidePullback.lift_base _ _ _ _

/-- The first factor of a fibre product as a path from the point given by the other factors. -/
noncomputable def pathFiberNerveFwd (p : ℕ) : pathFiberNerve g y (p + 1) ⟶
    TopCat.of (MappingPathFiber (g.comp (pathFiberNerveBase g y p).hom) y) :=
  TopCat.ofHom ⟨fun w ↦ ⟨(pathFiberNerveTail g y p w, (pathFiberNerveπ g y (p + 1) 0 w).val.2),
    (pathFiberNerveπ g y (p + 1) 0 w).2.1.trans (congrArg g ((pathFiberNerveπ_base 0 w).trans
      (ConcreteCategory.congr_hom (pathFiberNerveTail_base g y p) w).symm)),
    (pathFiberNerveπ g y (p + 1) 0 w).2.2⟩,
    ((pathFiberNerveTail g y p).hom.continuous.prodMk ((continuous_snd.comp
      continuous_subtype_val).comp (pathFiberNerveπ g y (p + 1) 0).hom.continuous)).subtype_mk _⟩

/-- The point of the homotopy fibre of `g` given by a path at the base of a fibre product. -/
noncomputable def pathFiberNerveHead (p : ℕ) :
    TopCat.of (MappingPathFiber (g.comp (pathFiberNerveBase g y p).hom) y) ⟶
      TopCat.of (MappingPathFiber g y) :=
  TopCat.ofHom ⟨fun x ↦ ⟨(pathFiberNerveBase g y p x.val.1, x.val.2), x.2⟩,
    (((pathFiberNerveBase g y p).hom.continuous.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- The inverse of `TopComb.pathFiberNerveFwd`. -/
noncomputable def pathFiberNerveBwd (p : ℕ) :
    TopCat.of (MappingPathFiber (g.comp (pathFiberNerveBase g y p).hom) y) ⟶
      pathFiberNerve g y (p + 1) :=
  WidePullback.lift (TopCat.ofHom (MappingPathFiber.proj _ y) ≫ pathFiberNerveBase g y p)
    (Fin.cases (pathFiberNerveHead g y p)
      fun i ↦ TopCat.ofHom (MappingPathFiber.proj _ y) ≫ pathFiberNerveπ g y p i) (by
        refine Fin.cases ?_ fun i ↦ ?_
        · ext x
          exact (MappingPathFiber.proj_apply g y _).trans (congrArg (pathFiberNerveBase g y p)
            (MappingPathFiber.proj_apply _ y x).symm)
        · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            (WidePullback.π_arrow (fun _ : Fin (p + 1) ↦ pathFiberProj g y) i)))

theorem pathFiberNerveBwd_π_zero (p : ℕ) :
    pathFiberNerveBwd g y p ≫ pathFiberNerveπ g y (p + 1) 0 = pathFiberNerveHead g y p :=
  WidePullback.lift_π _ _ _ _ _

theorem pathFiberNerveBwd_π_succ (p : ℕ) (i : Fin (p + 1)) :
    pathFiberNerveBwd g y p ≫ pathFiberNerveπ g y (p + 1) i.succ =
      TopCat.ofHom (MappingPathFiber.proj _ y) ≫ pathFiberNerveπ g y p i :=
  WidePullback.lift_π _ _ _ _ _

theorem pathFiberNerveBwd_tail (p : ℕ) :
    pathFiberNerveBwd g y p ≫ pathFiberNerveTail g y p =
      TopCat.ofHom (MappingPathFiber.proj _ y) := by
  refine WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathFiberNerveTail_π g y p i)).trans
      (pathFiberNerveBwd_π_succ g y p i))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathFiberNerveTail_base g y p)).trans
      (WidePullback.lift_base _ _ _ _))

theorem pathFiberNerveFwd_proj (p : ℕ) :
    pathFiberNerveFwd g y p ≫ TopCat.ofHom (MappingPathFiber.proj _ y) =
      pathFiberNerveTail g y p :=
  TopCat.ext fun _ ↦ MappingPathFiber.proj_apply _ y _

/-- **The fibre products of the homotopy fibre** `E → Z` of `g` are iterated homotopy fibres: the
product of `p + 2` factors is the homotopy fibre of `g` on the product of the last `p + 1`. -/
noncomputable def pathFiberNerveIso (p : ℕ) : pathFiberNerve g y (p + 1) ≅
    TopCat.of (MappingPathFiber (g.comp (pathFiberNerveBase g y p).hom) y) where
  hom := pathFiberNerveFwd g y p
  inv := pathFiberNerveBwd g y p
  hom_inv_id := by
    refine WidePullback.hom_ext _ _ _ (Fin.cases ?_ fun i ↦ ?_) ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (WidePullback.lift_base _ _ _ _)).trans ?_)
      rw [← Category.assoc, pathFiberNerveFwd_proj, pathFiberNerveTail_base, Category.id_comp]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pathFiberNerveBwd_π_zero g y p)).trans (TopCat.ext fun w ↦ Subtype.ext (Prod.ext ?_ rfl)))
      exact (ConcreteCategory.congr_hom (pathFiberNerveTail_base g y p) w).trans
        (pathFiberNerveπ_base 0 w).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pathFiberNerveBwd_π_succ g y p i)).trans ?_)
      rw [← Category.assoc, pathFiberNerveFwd_proj, pathFiberNerveTail_π, Category.id_comp]
      rfl
  inv_hom_id := TopCat.ext fun x ↦ Subtype.ext (Prod.ext
    ((ConcreteCategory.congr_hom (pathFiberNerveBwd_tail g y p) x).trans
      (MappingPathFiber.proj_apply _ y x))
    (congrArg (fun q : MappingPathFiber g y ↦ q.val.2)
      (ConcreteCategory.congr_hom (pathFiberNerveBwd_π_zero g y p) x)))

/-- The Čech nerve of the homotopy fibre `E → Z` starts with `E`. -/
theorem isIso_pathFiberNerveπ_zero : IsIso (pathFiberNerveπ g y 0 0) := by
  refine ⟨WidePullback.lift (pathFiberProj g y) (fun _ ↦ 𝟙 _) (fun _ ↦ Category.id_comp _), ?_,
    WidePullback.lift_π _ _ _ _ _⟩
  refine WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (Category.assoc _ _ _).trans ((congrArg (pathFiberNerveπ g y 0 0 ≫ ·)
      (WidePullback.lift_π _ _ _ _ _)).trans ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (pathFiberNerveπ g y 0 0 ≫ ·)
      (WidePullback.lift_base _ _ _ _)).trans ?_)
    exact (WidePullback.π_arrow _ _).trans (Category.id_comp _).symm

/-- Every singular simplex of `Z` lifts to the homotopy fibre of a map to a path-connected
space. -/
theorem exists_lift_pathFiberProj [PathConnectedSpace Y] (q : ℕ)
    (t : SimplexCategory.toTop.obj ⦋q⦌ ⟶ TopCat.of Z) : ∃ l, l ≫ pathFiberProj g y = t := by
  obtain ⟨y', ⟨H⟩⟩ := (id_nullhomotopic (SimplexCategory.toTop.{0}.obj ⦋q⦌)).comp_right
    (g.comp t.hom)
  let γ : Path y' y := PathConnectedSpace.somePath y' y
  let H' : (g.comp t.hom).Homotopy (ContinuousMap.const _ y) :=
    H.trans
      { toFun x := γ x.1
        continuous_toFun := by fun_prop
        map_zero_left _ := γ.source
        map_one_left _ := γ.target }
  refine ⟨TopCat.ofHom ⟨fun x ↦ ⟨(t x, ⟨fun s ↦ H' (s, x), by fun_prop⟩),
    H'.apply_zero x, H'.apply_one x⟩, ?_⟩, TopCat.ext fun x ↦ MappingPathFiber.proj_apply g y _⟩
  refine (t.hom.continuous.prodMk (ContinuousMap.curry ⟨fun p : _ × I ↦ H' (p.2, p.1),
    by fun_prop⟩).continuous).subtype_mk _

variable (R : Type) [CommRing R]

/-- The resolution of the singular chains of `Z` by those of the fibre products of the homotopy
fibre of a map `g : Z → Y`. -/
noncomputable def pathFiberResolution [PathConnectedSpace Y] :
    ChainResolution ((singularChains R).obj (TopCat.of Z)) :=
  cechResolution (pathFiberProj g y) R (exists_lift_pathFiberProj g y)

variable [IsDomain R] [IsPrincipalIdealRing R] [PathConnectedSpace (MappingPathFiber g y)]
  [PathConnectedSpace (Ω Y y)]

omit [IsDomain R] [IsPrincipalIdealRing R] [CommRing R] in
theorem pathConnectedSpace_pathFiberNerve (p : ℕ) : PathConnectedSpace (pathFiberNerve g y p) := by
  induction p with
  | zero =>
    have := isIso_pathFiberNerveπ_zero g y
    exact (TopCat.homeoOfIso (asIso (pathFiberNerveπ g y 0 0))).symm.surjective.pathConnectedSpace
      (TopCat.homeoOfIso (asIso (pathFiberNerveπ g y 0 0))).symm.continuous
  | succ p ih =>
    have := (pathFiberHomotopyEquiv (pathFiberNerveNullhomotopy g y p)).symm.pathConnectedSpace
    exact (TopCat.homeoOfIso (pathFiberNerveIso g y p)).symm.surjective.pathConnectedSpace
      (TopCat.homeoOfIso (pathFiberNerveIso g y p)).symm.continuous

/-- The homology of the fibre products of the homotopy fibre `E` of `g : Z → Y` is finitely
generated in degrees less than `N` if the homology of `E` and `ΩY` is. -/
theorem finite_homology_pathFiberNerve {N : ℕ}
    (hE : ∀ j < N, Module.Finite R
      (((singularChains R).obj (TopCat.of (MappingPathFiber g y))).homology j))
    (hY : ∀ j < N, Module.Finite R (((singularChains R).obj (TopCat.of (Ω Y y))).homology j))
    (p : ℕ) : ∀ j < N, Module.Finite R
      (((singularChains R).obj (pathFiberNerve g y p)).homology j) := by
  induction p with
  | zero =>
    intro j hj
    have := isIso_pathFiberNerveπ_zero g y
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (hE j hj) ((homologyFunctor _ _ j).mapIso
      ((singularChains R).mapIso (asIso (pathFiberNerveπ g y 0 0)))).toLinearEquiv.symm
  | succ p ih =>
    intro j hj
    have := pathConnectedSpace_pathFiberNerve g y p
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (finite_homology_pathFiber
      (pathFiberNerveNullhomotopy g y p) R (fun i hi ↦ hY i (hi.trans_lt hj))
      (fun i hi ↦ ih i (hi.trans hj)) (ih j hj)) ((homologyFunctor _ _ j).mapIso
        ((singularChains R).mapIso (pathFiberNerveIso g y p))).toLinearEquiv.symm

/-- **The homology of the base.** Let `E` be the homotopy fibre of a map `g : Z → Y`. If the
homology of `E` and of `ΩY` is finitely generated in degrees at most `n`, then so is `H_n(Z)`. -/
theorem finite_homology_of_pathFiber [PathConnectedSpace Y] {n : ℕ}
    (hE : ∀ j ≤ n, Module.Finite R
      (((singularChains R).obj (TopCat.of (MappingPathFiber g y))).homology j))
    (hY : ∀ j ≤ n, Module.Finite R (((singularChains R).obj (TopCat.of (Ω Y y))).homology j)) :
    Module.Finite R (((singularChains R).obj (TopCat.of Z)).homology n) :=
  (pathFiberResolution g y R).finite_homology fun p q hpq ↦
    finite_homology_pathFiberNerve g y R (N := n + 1) (fun j hj ↦ hE j (Nat.lt_succ_iff.1 hj))
      (fun j hj ↦ hY j (Nat.lt_succ_iff.1 hj)) p q (by omega)

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem finite_ker_of_mono_comp [IsNoetherianRing R] {A B C : ModuleCat.{0} R} (e : A ⟶ B)
    (f : B ⟶ C) (a : A ⟶ C) (h : e ≫ f = a) [Mono e] (hf : Module.Finite R (LinearMap.ker f.hom)) :
    Module.Finite R (LinearMap.ker a.hom) := by
  let φ : LinearMap.ker a.hom →ₗ[R] LinearMap.ker f.hom :=
    LinearMap.codRestrict _ (e.hom ∘ₗ (LinearMap.ker a.hom).subtype) fun x ↦
      (ConcreteCategory.congr_hom h x.1).trans x.2
  refine Module.Finite.of_injective φ fun x x' hx ↦ Subtype.ext ?_
  exact (ModuleCat.mono_iff_injective e).1 inferInstance (congrArg Subtype.val hx)

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- If `a` and `b` have a common section and the kernel of `a` is finitely generated, then so is
the image of `a - b`. -/
theorem finite_range_sub_of_section {A B : ModuleCat.{0} R} (a b : A ⟶ B) (s : B ⟶ A)
    (ha : s ≫ a = 𝟙 _) (hb : s ≫ b = 𝟙 _) (hk : Module.Finite R (LinearMap.ker a.hom)) :
    Module.Finite R (LinearMap.range (a - b).hom) := by
  refine Module.Finite.of_surjective ((a - b).hom.rangeRestrict ∘ₗ (LinearMap.ker a.hom).subtype) ?_
  rintro ⟨_, x, rfl⟩
  have h₁ (y : B) : a (s y) = y := ConcreteCategory.congr_hom ha y
  have h₂ (y : B) : b (s y) = y := ConcreteCategory.congr_hom hb y
  refine ⟨⟨x - s (a x), ?_⟩, Subtype.ext ?_⟩
  · rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.2 (h₁ (a x)).symm
  · change a (x - s (a x)) - b (x - s (a x)) = a x - b x
    rw [map_sub, map_sub, h₁, h₂]
    abel

/-- If the homology of `E` is finitely generated in degrees below `n` and that of `ΩY` in degrees at
most `n`, then the first differential of the resolution has a finitely generated image on `H_n`:
the two projections of `E ×_Z E` agree on the diagonal, and the kernel of a projection is finitely
generated. -/
theorem finite_range_pathFiberResolution_d_zero [PathConnectedSpace Y] {n : ℕ}
    (hE : ∀ j < n, Module.Finite R
      (((singularChains R).obj (TopCat.of (MappingPathFiber g y))).homology j))
    (hY : ∀ j ≤ n, Module.Finite R (((singularChains R).obj (TopCat.of (Ω Y y))).homology j)) :
    Module.Finite R (LinearMap.range
      (homologyMap ((pathFiberResolution g y R).d 0) n).hom) := by
  let W := (Arrow.mk (pathFiberProj g y)).cechNerve
  let G := singularChains R ⋙ homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n
  let a := G.map (W.δ (n := 0) 0)
  let b := G.map (W.δ (n := 0) 1)
  let s := G.map (W.σ (n := 0) 0)
  have hsa : s ≫ a = 𝟙 _ := (G.map_comp _ _).symm.trans
    ((congrArg G.map (W.δ_comp_σ_self (i := 0))).trans (G.map_id _))
  have hsb : s ≫ b = 𝟙 _ := (G.map_comp _ _).symm.trans
    ((congrArg G.map (W.δ_comp_σ_succ (i := 0))).trans (G.map_id _))
  have hd : homologyMap ((pathFiberResolution g y R).d 0) n = a - b :=
    (congrArg (fun φ ↦ homologyMap φ n) (cechResolution_d_zero (pathFiberProj g y) R
      (exists_lift_pathFiberProj g y))).trans
        ((homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map_sub)
  have hk : Module.Finite R (LinearMap.ker a.hom) := by
    have := pathConnectedSpace_pathFiberNerve g y 0
    have hf := finite_ker_pathFiber (pathFiberNerveNullhomotopy g y 0) R hY
      (finite_homology_pathFiberNerve g y R hE (fun j hj ↦ hY j hj.le) 0)
    have : IsIso (pathFiberNerveFwd g y 0) := (pathFiberNerveIso g y 0).isIso_hom
    exact finite_ker_of_mono_comp R (G.map (pathFiberNerveFwd g y 0))
      (G.map (TopCat.ofHom (MappingPathFiber.proj _ y))) a ((G.map_comp _ _).symm.trans
        (congrArg G.map (pathFiberNerveFwd_proj g y 0))) hf
  exact hd ▸ finite_range_sub_of_section R a b s hsa hsb hk

/-- **The homology of the homotopy fibre.** Let `E` be the homotopy fibre of a map `g : Z → Y`. If
the homology of `Z` and of `ΩY` is finitely generated in degrees at most `n`, then so is
`H_n(E)`. -/
theorem finite_homology_pathFiber_of_base [PathConnectedSpace Y] {n : ℕ}
    (hZ : ∀ j ≤ n, Module.Finite R (((singularChains R).obj (TopCat.of Z)).homology j))
    (hY : ∀ j ≤ n, Module.Finite R (((singularChains R).obj (TopCat.of (Ω Y y))).homology j)) :
    Module.Finite R (((singularChains R).obj (TopCat.of (MappingPathFiber g y))).homology n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hE : ∀ j < n, Module.Finite R
        (((singularChains R).obj (TopCat.of (MappingPathFiber g y))).homology j) := fun j hj ↦
      ih j hj (fun i hi ↦ hZ i (hi.trans hj.le)) (fun i hi ↦ hY i (hi.trans hj.le))
    have h := (pathFiberResolution g y R).finite_homology_zero (hZ n le_rfl)
      (finite_range_pathFiberResolution_d_zero g y R hE hY) fun p q hq ↦
        finite_homology_pathFiberNerve g y R hE (fun j hj ↦ hY j hj.le) p q hq
    have := isIso_pathFiberNerveπ_zero g y
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ h ((homologyFunctor _ _ n).mapIso
      ((singularChains R).mapIso (asIso (pathFiberNerveπ g y 0 0)))).toLinearEquiv

end TopComb
