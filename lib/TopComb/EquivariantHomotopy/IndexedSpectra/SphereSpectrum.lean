module

public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumTheories
public import TopComb.EquivariantHomotopy.StableLocalization.RepresentationClasses

/-!
# The spectrum of spheres

The spheres `S^V` of the complex representations of a group `G` form a spectrum in the sense of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.2), p. 141
(`TopComb.sphereSpectrum`). The structure maps `S^U ∧ S^V → S^W` are given by isomorphisms
`U ⊕ V ≅ W`. For the maps `h(W, V) : S^V → S^W` isomorphisms onto a chosen representation in each
isomorphism class are used, so that `h(W₃, W₂) h(W₂, W₁) = h(W₃, W₁)`. The homotopies in the axioms
are given by (6.1), p. 140.

The groups `χ_nᴳ(X; Y)` of this spectrum are the stable homotopy groups `ω_nᴳ(X; Y)`
(`TopComb.sphereClassesEquiv`, `TopComb.sphereGradedEquiv`). The isomorphisms are compatible with
the maps induced by maps of `X` and `Y` and with the suspension isomorphisms.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval

universe v u₁ u₂

namespace TopComb

open ComplexRep PointedGSpace StableSystem HomotopySpectrum

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

/-! ### Isomorphisms which depend only on the representations -/

namespace ComplexRep

variable {V W V₁ V₂ V₃ : ComplexRep G}

/-- The chosen representation in the isomorphism class of `V`. -/
def model (V : ComplexRep G) : ComplexRep G := Quotient.out (ComplexRepClass.mk V)

theorem exists_model_iso (V : ComplexRep G) : Nonempty (V.model.Iso V) := by
  obtain ⟨e, he⟩ := ComplexRepClass.mk_eq_mk_iff.1 (Quotient.out_eq (ComplexRepClass.mk V))
  exact ⟨⟨e, he⟩⟩

theorem model_eq : Nonempty (V.Iso W) → V.model = W.model :=
  fun ⟨e⟩ ↦ congrArg Quotient.out (ComplexRepClass.mk_eq_mk_iff.2 ⟨e.toEquiv, e.map_smul⟩)

/-- The isomorphism of equal representations. -/
def Iso.ofEq (h : V = W) : V.Iso W := h ▸ .refl V

theorem Iso.ofEq_ofEq (h : V₁ = V₂) (h' : V₂ = V₃) (v : V₁) :
    Iso.ofEq h' (Iso.ofEq h v) = Iso.ofEq (h.trans h') v := by
  subst h h'
  rfl

/-- The isomorphism `V ≅ W` of isomorphic representations which factors through the chosen
representation in the isomorphism class. -/
def modelIso (e : Nonempty (V.Iso W)) : V.Iso W :=
  (exists_model_iso V).some.symm.trans ((Iso.ofEq (model_eq e)).trans (exists_model_iso W).some)

theorem modelIso_modelIso (e : Nonempty (V₁.Iso V₂)) (e' : Nonempty (V₂.Iso V₃))
    (e'' : Nonempty (V₁.Iso V₃)) (v : V₁) : modelIso e' (modelIso e v) = modelIso e'' v := by
  simp only [modelIso, Iso.trans_apply, Iso.symm_apply_apply, Iso.ofEq_ofEq]

end ComplexRep

namespace PointedGSpace

/-! ### Maps between spheres -/

variable {U V W W' : ComplexRep G}

/-- Isomorphisms of complex representations induce homotopic maps of spheres (T. tom Dieck,
*Transformation Groups*, (6.1), p. 140). -/
theorem isoHo_eq (k k' : V.Iso W) : isoHo k = isoHo k' := by
  let ρ : Representation ℂ G W := Representation.ofDistribMulAction ℂ G W
  obtain ⟨H, H0, H1, H2⟩ := exists_equivariant_linearEquiv_homotopy ρ ρ (.refl ℂ W)
    (k.symm.trans k').toEquiv (fun _ _ ↦ rfl) (k.symm.trans k').map_smul
  choose E hE hEG using H2
  have h : isoHo (Iso.refl W) = isoHo (k.symm.trans k') := of_eq_of_homotopic ⟨{
    toFun := fun p ↦ OnePoint.map (E p.1) p.2
    continuous_toFun := continuous_onePoint_family (fun t ↦ (E t).restrictScalars ℝ)
      (H.continuous.congr fun p ↦ hE p.1 p.2)
    map_zero_left := fun x ↦ congrArg (fun f : W → W ↦ OnePoint.map f x)
      (funext fun w ↦ (hE 0 w).symm.trans (H0 w))
    map_one_left := fun x ↦ congrArg (fun f : W → W ↦ OnePoint.map f x)
      (funext fun w ↦ (hE 1 w).symm.trans (H1 w))
    prop' := fun t g x ↦ by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe w => exact congrArg OnePoint.some (hEG t g w) }, fun _ ↦ rfl⟩
  have h1 : ∀ l : W.Iso W, isoHo l ⊚ isoHo k = isoHo (k.trans l) := fun l ↦
    congrArg of (Subtype.ext (EquivariantMap.ext fun x ↦ by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe v => rfl))
  have h2 := congrArg (· ⊚ isoHo k) h
  simp only [h1] at h2
  refine (Eq.trans ?_ h2).trans ?_
  · exact congrArg of (Subtype.ext (EquivariantMap.ext fun x ↦ by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe v => rfl))
  · refine congrArg of (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg (fun v ↦ OnePoint.some (k' v)) (k.symm_apply_apply v)

/-- The map `S^U ∧ S^V → S^W` of an isomorphism `U ⊕ V ≅ W`. -/
def sphereMul (e : (U.prod V).Iso W) :
    PointedEquivariantMap G (susp U (repSphere G V)) (repSphere G W) (susp U (repSphere G V)).pt
      (repSphere G W).pt :=
  Smash.desc (repSphere G U).smul_pt (repSphere G V).smul_pt (repSphere G W).smul_pt
    (fun (u : OnePoint U) (v : OnePoint V) ↦ sphereAdd e.real (u, v))
    (continuous_sphereAdd e.real)
    (fun g u v ↦ by
      induction u using OnePoint.rec with
      | infty => rfl
      | coe u => induction v using OnePoint.rec with
        | infty => rfl
        | coe v => exact congrArg OnePoint.some (e.map_smul g (u, v)))
    (sphereAdd_infty_left _) (sphereAdd_infty_right _)

theorem sphereMul_smk (e : (U.prod V).Iso W) (u : OnePoint U) (v : OnePoint V) :
    (sphereMul e).1 (smk (A := repSphere G U) (B := repSphere G V) u v) =
      sphereAdd e.real (u, v) := rfl

theorem of_sphereMul_trans (e : (U.prod V).Iso W) (k : W.Iso W') :
    of (sphereMul (e.trans k)) = isoHo k ⊚ of (sphereMul e) :=
  of_eq_of (f₀ := sphereMul (e.trans k)) (f₁ := (repSphereMap k.real k.map_smul).comp (sphereMul e))
    fun u v ↦ by
      induction u using OnePoint.rec with
      | infty => rfl
      | coe u => induction v using OnePoint.rec with
        | infty => rfl
        | coe v => rfl

/-- The class of the map `S^U ∧ S^V → S^W` does not depend on the isomorphism `U ⊕ V ≅ W`. -/
theorem of_sphereMul_eq (e e' : (U.prod V).Iso W) : of (sphereMul e) = of (sphereMul e') := by
  have h1 : e = e.trans (.refl W) := rfl
  have h2 : of (sphereMul e') = of (sphereMul (e.trans (e.symm.trans e'))) :=
    of_eq_of fun u v ↦ by
      induction u using OnePoint.rec with
      | infty => rfl
      | coe u => induction v using OnePoint.rec with
        | infty => rfl
        | coe v => exact congrArg (fun p ↦ OnePoint.some (e' p)) (e.symm_apply_apply (u, v)).symm
  rw [h1, h2, of_sphereMul_trans, of_sphereMul_trans, isoHo_eq]

/-- The identification `S^U ∧ S^V ∧ Y ≅ S^W ∧ Y` is given by the map `S^U ∧ S^V → S^W`. -/
theorem hoLeft_sphereMul (e : (U.prod V).Iso W) (Y : PointedGSpace.{u₁} G) :
    hoLeft Y (of (sphereMul e)) ⊚ assocHo (repSphere G U) (repSphere G V) Y = joinHo e Y :=
  of_eq_of₂ (f₀ := (mapLeft Y (sphereMul e)).comp (assocLeft (repSphere G U) (repSphere G V) Y))
    (f₁ := sumMap (U := U) (V := V) e.real e.map_smul Y) fun u v y ↦
      (sumMap_smk (U := U) (V := V) e.real e.map_smul Y u v y).symm

end PointedGSpace

/-! ### The spectrum of spheres -/

theorem of_repSphereMap_symm_comp {V W : ComplexRep G} (e : V.Iso W) :
    (repSphereMap e.symm.real e.symm.map_smul).comp (repSphereMap e.real e.map_smul) =
      .id G (repSphere G V).pt :=
  Subtype.ext (EquivariantMap.ext fun x ↦ by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (e.symm_apply_apply v))

variable (G) in
/-- **The spectrum of spheres** (T. tom Dieck, *Transformation Groups*, p. 141): the spaces are
`E(V) = S^V`. -/
def sphereSpectrum : IndexedSpectrum.{v, 0} G where
  space V := repSphere G V
  str e := sphereMul e.some
  h e := repSphereMap (modelIso e).real (modelIso e).map_smul
  h_equiv e := ⟨repSphereMap (modelIso e).symm.real (modelIso e).symm.map_smul, by
    rw [of_repSphereMap_symm_comp]
    exact .refl _, by
    have h := of_repSphereMap_symm_comp (modelIso e).symm
    exact h ▸ .refl _⟩
  h_comp e e' e'' := Subtype.ext (EquivariantMap.ext fun x ↦ by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (modelIso_modelIso e e' e'' v))
  str_h {U U' V₁ V₂ W₁ W₂} k e e' e₁ e₂ := by
    refine Quotient.exact (?_ : isoHo (modelIso e') ⊚ of (sphereMul e₁.some) = of
      ((sphereMul e₂.some).comp ((mapLeft (repSphere G V₂) (repSphereMap k.real k.map_smul)).comp
        (mapRight (repSphere G U) (repSphereMap (modelIso e).real (modelIso e).map_smul)))))
    rw [← of_sphereMul_trans, of_sphereMul_eq _ ((k.prod (modelIso e)).trans e₂.some)]
    refine of_eq_of fun u v ↦ ?_
    induction u using OnePoint.rec with
    | infty => rfl
    | coe u => induction v using OnePoint.rec with
      | infty => rfl
      | coe v => rfl
  str_str U V W := by
    refine Quotient.exact (?_ : of (sphereMul (U := U) (V := V.prod W) _) ⊚
      hoRight (repSphere G U) (of (sphereMul (U := V) (V := W) _)) =
        of (sphereMul (U := U.prod V) (V := W) _) ⊚ joinHo (.refl (U.prod V)) (repSphere G W))
    rw [of_sphereMul_eq _ (.refl (U.prod (V.prod W))), of_sphereMul_eq _ (.refl (V.prod W)),
      of_sphereMul_eq _ (.assoc U V W)]
    refine of_eq_of₂ (f₀ := (sphereMul (.refl (U.prod (V.prod W)))).comp
      (mapRight (repSphere G U) (sphereMul (.refl (V.prod W)))))
      (f₁ := (sphereMul (.assoc U V W)).comp (sumMap (U := U) (V := V) (Iso.refl (U.prod V)).real
        (Iso.refl (U.prod V)).map_smul (repSphere G W))) fun u v w ↦ ?_
    refine Eq.trans ?_ (congrArg (sphereMul (.assoc U V W)).1 (sumMap_smk (U := U) (V := V)
      (Iso.refl (U.prod V)).real (Iso.refl (U.prod V)).map_smul (repSphere G W) u v w)).symm
    induction u using OnePoint.rec with
    | infty => rfl
    | coe u => induction v using OnePoint.rec with
      | infty => rfl
      | coe v => induction w using OnePoint.rec with
        | infty => rfl
        | coe w => rfl

variable (G) in
/-- The homotopy spectrum of the spectrum of spheres. -/
abbrev sphereHomotopySpectrum : HomotopySpectrum.{v, 0} G := (sphereSpectrum G).toHomotopySpectrum

/-! ### Comparison with the stable homotopy groups -/

section Comparison

variable {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G} {U V W : ComplexRep G}

/-- The maps `b_{W,V}` of the spectrum of spheres are the stabilization maps
`[S^V ∧ X, S^V ∧ Y] → [S^W ∧ X, S^W ∧ Y]`. -/
theorem sphere_bond_eq (e : (U.prod V).Iso W) (c : HoMap (susp V X) (susp V Y)) :
    bond (E := sphereHomotopySpectrum G) e c =
      stab (hx₀ := X.smul_pt) (hy₀ := Y.smul_pt) (U := U) (V := V) e.toEquiv e.map_smul c := by
  have h : hoLeft Y ((sphereHomotopySpectrum G).str e) ⊚
      assocHo (repSphere G U) (repSphere G V) Y = joinHo e Y :=
    (congrArg (hoLeft Y · ⊚ assocHo _ _ Y) (of_sphereMul_eq _ e)).trans (hoLeft_sphereMul e Y)
  refine Eq.trans (comp_assoc (hoLeft Y ((sphereHomotopySpectrum G).str e)) (assocHo (repSphere G U)
    (repSphere G V) Y) (hoRight (repSphere G U) c ⊚ splitHo e X)).symm ?_
  refine (congrArg (· ⊚ hoRight (repSphere G U) c ⊚ splitHo e X) h).trans ?_
  induction c using Quotient.inductionOn with
  | h f => rfl

/-- The map from the group `χ₀ᴳ(X; Y)` of the spectrum of spheres to `ω₀ᴳ(X; Y)`. -/
def sphereClassesFun : (sphereHomotopySpectrum G).Classes X Y →
    StableClasses X.smul_pt Y.smul_pt :=
  StableSystem.lift (T := (((sphereHomotopySpectrum G).smash Y).system X).toStableSystem)
    (fun V (c : HoMap (susp V X) (susp V Y)) ↦ stableClass (V := V) c)
    fun {U V W} e (c : HoMap (susp V X) (susp V Y)) ↦
      (congrArg (stableClass (V := W)) ((str_comp_stabHo (E := sphereHomotopySpectrum G) e c).trans
        (sphere_bond_eq e c))).trans (stableClass_stab (U := U) (V := V) e.map_smul c)

theorem sphereClassesFun_rep (c : HoMap (susp V X) (susp V Y)) :
    sphereClassesFun (rep (E := sphereHomotopySpectrum G) c) = stableClass (V := V) c :=
  StableSystem.lift_cls (T := (((sphereHomotopySpectrum G).smash Y).system X).toStableSystem) _ _ c

/-- **The groups of the spectrum of spheres**: the group `χ₀ᴳ(X; Y)` of the spectrum of spheres is
the stable homotopy group `ω₀ᴳ(X; Y)`. -/
def sphereClassesEquiv (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    (sphereHomotopySpectrum G).Classes X Y ≃+ StableClasses X.smul_pt Y.smul_pt :=
  AddEquiv.ofBijective (AddMonoidHom.mk' sphereClassesFun fun z w ↦ by
      obtain ⟨V, c, d, rfl, rfl⟩ := StableSystem.exists_cls_eq₂ (line G) z w
      have h := rep_add (E := sphereHomotopySpectrum G) (X := X) (Y := Y) (V := V) c d
      refine (congrArg sphereClassesFun h.symm).trans ((sphereClassesFun_rep _).trans ?_)
      refine (stableClass_add (V := V) (hx₀ := X.smul_pt) (hy₀ := Y.smul_pt) c d).trans ?_
      exact congrArg₂ (· + ·) (sphereClassesFun_rep _).symm (sphereClassesFun_rep _).symm) <| by
    constructor
    · intro z w h
      obtain ⟨V, c, rfl⟩ := HomotopySpectrum.exists_rep_eq z
      obtain ⟨V', d, rfl⟩ := HomotopySpectrum.exists_rep_eq w
      have h1 : stableClass (V := V) (hx₀ := X.smul_pt) (hy₀ := Y.smul_pt) c =
          stableClass (V := V') d :=
        (sphereClassesFun_rep c).symm.trans (h.trans (sphereClassesFun_rep d))
      obtain ⟨L, U, U', φ, hφ, φ', hφ', h2⟩ := stableClass_eq_iff.1 h1
      let e : (U.toRep.prod V).Iso L.toRep := ⟨φ, hφ⟩
      let e' : (U'.toRep.prod V').Iso L.toRep := ⟨φ', hφ'⟩
      rw [← rep_bond e c, ← rep_bond e' d]
      exact congrArg rep ((sphere_bond_eq e c).trans (h2.trans (sphere_bond_eq e' d).symm))
    · intro z
      obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
      exact ⟨rep (E := sphereHomotopySpectrum G) (V := M.toRep) c, sphereClassesFun_rep _⟩

@[simp]
theorem sphereClassesEquiv_rep (c : HoMap (susp V X) (susp V Y)) :
    sphereClassesEquiv X Y (rep (E := sphereHomotopySpectrum G) c) = stableClass (V := V) c :=
  sphereClassesFun_rep c

/-- The comparison is natural. -/
theorem sphereClassesEquiv_mapHom (α : PointedEquivariantMap G X' X X'.pt X.pt)
    (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt) (z) :
    sphereClassesEquiv X' Y' (mapHom (of α) (of β) z) =
      StableClasses.mapHom α β (sphereClassesEquiv X Y z) := by
  obtain ⟨V, c, rfl⟩ := HomotopySpectrum.exists_rep_eq z
  refine (congrArg (sphereClassesEquiv X' Y') (mapHom_rep _ _ c)).trans
    ((sphereClassesEquiv_rep (V := V) _).trans ?_)
  refine Eq.trans ?_ (congrArg (StableClasses.mapHom α β) (sphereClassesEquiv_rep c)).symm
  refine Eq.trans ?_ (StableClasses.map_stableClass_of (V := V) α β c).symm
  induction c using Quotient.inductionOn with
  | h f => rfl

/-- The comparison commutes with the suspension homomorphisms `σ_A`. -/
theorem sphereClassesEquiv_suspend (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] (z) :
    sphereClassesEquiv (susp A X) (susp A Y) (HomotopySpectrum.suspend A z) =
      StableClasses.suspend A (sphereClassesEquiv X Y z) := by
  obtain ⟨V, c, rfl⟩ := HomotopySpectrum.exists_rep_eq z
  refine (congrArg (sphereClassesEquiv (susp A X) (susp A Y)) (suspend_rep A c)).trans
    ((sphereClassesEquiv_rep (V := V) _).trans ?_)
  refine Eq.trans ?_ (congrArg (StableClasses.suspend A) (sphereClassesEquiv_rep c)).symm
  refine Eq.trans ?_ (StableClasses.suspend_stableClass (V := V) A c).symm
  refine congrArg (stableClass (V := V)) ?_
  induction c using Quotient.inductionOn with
  | h f =>
    have ht : ∀ (Z : PointedGSpace.{u₂} G) (w : susp A (susp V Z)),
        (twistMap Z.smul_pt A V).1 w = (exchange (repSphere G A) (repSphere G V) Z).1 w :=
      fun Z w ↦ congrArg (fun r : PointedEquivariantMap G (susp A (susp V Z)) _ _ _ ↦ r.1 w)
        (hom_ext₂ (S := repSphere G A) (A := repSphere G V) (B := Z) (T := susp V (susp A Z))
          (f₀ := twistMap Z.smul_pt A V)
          (f₁ := exchange (repSphere G A) (repSphere G V) Z)
          fun a v x ↦ twistMap_mk Z.smul_pt a v x)
    refine of_eq_of₂ (f₀ := (exchange (repSphere G A) (repSphere G V) Y).comp
      ((mapRight (repSphere G A) f).comp (exchange (repSphere G V) (repSphere G A) X)))
      (f₁ := suspendMap A f) fun v a x ↦ ?_
    refine Eq.trans ?_ (congrArg (suspendMap A f).1 (twistMap_mk X.smul_pt a v x))
    exact ((suspendMap_twistMap f a _).trans (ht Y _)).symm

/-- **The graded groups of the spectrum of spheres**: `χ_nᴳ(X; Y) ≅ ω_nᴳ(X; Y)`. -/
def sphereGradedEquiv (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) : ∀ n : ℤ,
    (sphereHomotopySpectrum G).Graded X Y n ≃+ GradedStableClasses X.smul_pt Y.smul_pt n
  | .ofNat 0 => sphereClassesEquiv X Y
  | .ofNat (n + 1) => sphereClassesEquiv (susp (TrivialRep G (n + 1)) X) Y
  | .negSucc n => sphereClassesEquiv X (susp (TrivialRep G (n + 1)) Y)

theorem sphereGradedEquiv_gradedMap (α : PointedEquivariantMap G X' X X'.pt X.pt)
    (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt) (n : ℤ) (z) :
    sphereGradedEquiv X' Y' n (gradedMap (of α) (of β) n z) =
      gradedMapHom α β n (sphereGradedEquiv X Y n z) :=
  match n with
  | .ofNat 0 => sphereClassesEquiv_mapHom α β z
  | .ofNat (n + 1) =>
    sphereClassesEquiv_mapHom (mapRight (repSphere G (TrivialRep G (n + 1))) α) β z
  | .negSucc n => sphereClassesEquiv_mapHom α (mapRight (repSphere G (TrivialRep G (n + 1))) β) z

/-- The comparison commutes with the suspension isomorphisms (6.5). -/
theorem sphereGradedEquiv_gradedSuspendRight (n : ℤ) (z) :
    sphereGradedEquiv X (susp (TrivialRep G 1) Y) (n + 1)
        (HomotopySpectrum.gradedSuspendRight X Y n z) =
      TopComb.gradedSuspendRight X.smul_pt Y.smul_pt n (sphereGradedEquiv X Y n z) :=
  match n with
  | .ofNat 0 => sphereClassesEquiv_suspend (TrivialRep G 1) z
  | .ofNat (n + 1) => (sphereClassesEquiv_mapHom (sumInv (trivialSum' G (n + 1)) (fun _ _ ↦ rfl) X)
      (.id G _) _).trans (congrArg (StableClasses.mapHom _ _)
        (sphereClassesEquiv_suspend (TrivialRep G 1) z))
  | .negSucc 0 => rfl
  | .negSucc (n + 1) =>
    sphereClassesEquiv_mapHom (.id G _) (sumInv (trivialSum G (n + 1) 1) (fun _ _ ↦ rfl) Y) z

/-- The comparison commutes with the suspension isomorphisms (6.6). -/
theorem sphereGradedEquiv_gradedSuspendLeft (n : ℤ) (z) :
    sphereGradedEquiv (susp (TrivialRep G 1) X) Y n
        (HomotopySpectrum.gradedSuspendLeft X Y n z) =
      TopComb.gradedSuspendLeft X.smul_pt Y.smul_pt n (sphereGradedEquiv X Y (n + 1) z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) =>
    sphereClassesEquiv_mapHom (sumMap (trivialSum G (n + 1) 1) (fun _ _ ↦ rfl) X) (.id G _) z
  | .negSucc 0 => sphereClassesEquiv_suspend (TrivialRep G 1) z
  | .negSucc (n + 1) => (sphereClassesEquiv_mapHom (.id G _)
      (sumMap (trivialSum' G (n + 1)) (fun _ _ ↦ rfl) Y) _).trans
        (congrArg (StableClasses.mapHom _ _) (sphereClassesEquiv_suspend (TrivialRep G 1) z))

end Comparison

end TopComb
