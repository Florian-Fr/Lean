module

public import TopComb.CechBorel.DualityNonhomologous
public import TopComb.CechBorel.OddPrimeEvaluation

/-!
# Equivariant classes at a fixed point

Let a group `G` of prime order `p` act on `X` with fixed point set `F`, and let `x ∈ F`.

* `CechBorel.dehomogenize_natural`: setting `s = t = 1` is natural for maps of spaces with trivial
  action;
* `CechBorel.atPoint`: the restriction `Ȟ_Gⁿ(X; ℤ_p) → Hⁿ(BG; ℤ_p)` to the point `x`;
* `CechBorel.fixedDehomogenize`: the restriction to `F` with `s = t = 1`;
* `CechBorel.TTorsion.of_restrict_eq_zero`: a class of a finitistic space with cohomology of bounded
  degree that vanishes on `F` is annihilated by a power of `t`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

section Natural

variable {F F' : Type u} [TopologicalSpace F] [TopologicalSpace F'] [MulAction G F]
  [MulAction G F'] (hF : ∀ (g : G) (x : F), g • x = x) (hF' : ∀ (g : G) (x : F'), g • x = x)
  {f : F' → F} (hf : Continuous f)

include hF hF' in
omit [TopologicalSpace F] [TopologicalSpace F'] in
theorem equivariant_of_trivial (g : G) (x : F') : f (g • x) = g • f x := by
  rw [hF, hF']

/-- **The map along the projection of a space with trivial action is natural.** -/
theorem fromBase_natural (n : ℕ) (x : CohomologyGroup (ZMod p) F n) :
    borelGroupMap (p := p) (G := G) hf (equivariant_of_trivial hF hF') n
        ((fromBase (G := G) p (∅ : Set F) hF n).hom x) =
      (fromBase (G := G) p (∅ : Set F') hF' n).hom (groupMap hf n x) := by
  have hAB : (∅ : Set F') ⊆ f ⁻¹' ∅ := Set.empty_subset _
  have h₁ := trivialGroupIso_naturality (M := Fp.{u} p) hf hAB n
  have h₂ : (trivialGroupIso (∅ : Set F) (Fp.{u} p) n).inv ≫
      cohomologyInMap (MonoidHom.id PUnit.{1}) hf (fun _ _ => rfl) (Set.subset_univ _) hAB
        (CoeffHom.id (trivialCoeff PUnit.{1} (Fp.{u} p))) n =
      Cech.cohomologyMap .rel (Fp.{u} p) n hf (fun _ _ => rfl) hAB ≫
        (trivialGroupIso (∅ : Set F') (Fp.{u} p) n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₃ := cohomologyInMap_comp (α := MonoidHom.id G) (β := (1 : G →* PUnit.{1}))
    (f := f) (f' := (id : F → F)) (A := Set.univ) (B := ∅) (A' := Set.univ) (B' := ∅)
    (A'' := Set.univ) (B'' := ∅) hf (equivariant_of_trivial hF hF') continuous_id
    (fun g x => hF g x) hf (fun g x => congrArg f (hF' g x)) (Set.subset_univ _) hAB subset_rfl
    subset_rfl (Set.subset_univ _) hAB
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{u} p →ₗ[ZMod p] Fp.{u} p))
    (CoeffHom.id _) n
  have h₄ := cohomologyInMap_comp (α := (1 : G →* PUnit.{1})) (β := MonoidHom.id PUnit.{1})
    (f := (id : F' → F')) (f' := f) (A := Set.univ) (B := ∅) (A' := Set.univ) (B' := ∅)
    (A'' := Set.univ) (B'' := ∅) continuous_id (fun g x => hF' g x) hf (fun _ _ => rfl) hf
    (fun g x => congrArg f (hF' g x)) subset_rfl subset_rfl (Set.subset_univ _) hAB
    (Set.subset_univ _) hAB (CoeffHom.id (trivialCoeff PUnit.{1} (Fp.{u} p)))
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) (LinearMap.id : Fp.{u} p →ₗ[ZMod p] Fp.{u} p)) n
  have e : fromBase (G := G) p (∅ : Set F) hF n ≫ cohomologyInMap (MonoidHom.id G) hf
      (equivariant_of_trivial hF hF') (Set.subset_univ _) hAB (CoeffHom.id _) n =
      Cech.cohomologyMap .rel (Fp.{u} p) n hf (fun _ _ => rfl) hAB ≫
        fromBase (G := G) p (∅ : Set F') hF' n := by
    rw [fromBase, fromBase, ← Category.assoc, ← h₂, Category.assoc, Category.assoc]
    exact congrArg _ (h₃.symm.trans h₄)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- The ring map of the projection of a space with trivial action is natural. -/
theorem baseRingMap_natural (x : CohomologyRing (ZMod p) F) :
    borelRingMap (p := p) (G := G) hf (equivariant_of_trivial hF hF') (baseRingMap hF x) =
      baseRingMap hF' (cohomologyRingMap hf x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i x =>
    rw [baseRingMap_of, borelRingMap_of, cohomologyRingMap_of, baseRingMap_of]
    exact congrArg _ (fromBase_natural hF hF' hf i x)

/-- **Setting `s = t = 1` is natural** for maps of spaces with trivial action. -/
theorem dehomogenize_natural [T2Space F] [T2Space F'] (W : ClassifyingGenerators.{u} p G)
    (hG : Nat.card G = p) (z : BorelRing p G F) :
    dehomogenize W hG hF' (borelRingMap hf (equivariant_of_trivial hF hF') z) =
      cohomologyRingMap hf (dehomogenize W hG hF z) := by
  induction z using borelRing_induction W hF (hG := hG) with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | h a i x =>
    rw [map_mul, borelRingMap_pull, baseRingMap_natural hF hF' hf, dehomogenize_pull_mul_base,
      dehomogenize_pull_mul_base]

end Natural

variable (W : ClassifyingGenerators.{u} p G) (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X]

attribute [local instance] fixedAction

section Point

variable (x : MulAction.fixedPoints G X)

omit [TopologicalSpace X] in
theorem equivariant_const (g : G) (y : PUnit.{u + 1}) :
    (fun _ : PUnit.{u + 1} => (x : X)) (g • y) = g • (fun _ : PUnit.{u + 1} => (x : X)) y :=
  (x.2 g).symm

/-- **The restriction to a fixed point** `Ȟ_Gⁿ(X; ℤ_p) → Hⁿ(BG; ℤ_p)`. -/
def atPoint (n : ℕ) : BorelGroup p G X n →ₗ[ZMod p] BorelGroup p G PUnit.{u + 1} n :=
  pairPull continuous_const (equivariant_const x) (Set.empty_subset _) n

theorem atPoint_wAct {n i : ℕ} (z : BorelGroup p G X i) :
    atPoint x n (wAct W n i z) = wAct W n i (atPoint x i z) :=
  pairPull_wAct _ _ _ W z

theorem atPoint_one : atPoint x 0 (borelOne : BorelGroup p G X 0) = borelOne :=
  borelGroupMap_one continuous_const (equivariant_const x)

/-- The products `w_n · 1` do not vanish at a fixed point. -/
theorem atPoint_wAct_one_ne_zero (n : ℕ) :
    atPoint x n (wAct W n 0 (borelOne : BorelGroup p G X 0)) ≠ 0 := by
  rw [atPoint_wAct, atPoint_one, wAct_eq W (add_zero n), act_apply]
  have e : (fromPoint (X := PUnit.{u + 1}) (G := G) Set.univ n).hom (W.w n) = W.w n :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_id continuous_id
      (fun _ _ => rfl) subset_rfl subset_rfl n)) _
  rw [e]
  exact fun h => W.ne_zero n ((classifyingCup_one p _).symm.trans h)

end Point

variable [ContinuousConstSMul G X] [T2Space X]

variable (X) in
/-- **The restriction to the fixed point set with `s = t = 1`.** -/
def fixedDehomogenize :
    BorelRing p G X →ₗ[ZMod p] CohomologyRing (ZMod p) (MulAction.fixedPoints G X) :=
  dehomogenize W hG fixedAction_smul ∘ₗ
    (borelRingMap (p := p) (G := G) (X := MulAction.fixedPoints G X)
      continuous_subtype_val val_smul_fixed).toLinearMap

omit [ContinuousConstSMul G X] in
/-- A class that vanishes at a fixed point `x` gives a class of the fixed point set that vanishes
at `x`. -/
theorem restrict_fixedDehomogenize_eq_zero (x : MulAction.fixedPoints G X) {n : ℕ}
    {z : BorelGroup p G X n} (h : atPoint x n z = 0) :
    cohomologyRingMap (R := ZMod p) (X := PUnit.{u + 1}) (Y := MulAction.fixedPoints G X)
      (continuous_const (y := x))
        (fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n z)) = 0 := by
  have hP : ∀ (g : G) (y : PUnit.{u + 1}), g • y = y := fun _ _ => rfl
  refine (dehomogenize_natural fixedAction_smul hP (continuous_const (y := x)) W hG
    (borelRingMap (p := p) (G := G) (X := MulAction.fixedPoints G X)
      continuous_subtype_val val_smul_fixed (DirectSum.of (BorelGroup p G X) n z))).symm.trans ?_
  refine (congrArg (dehomogenize W hG hP) ?_).trans (map_zero _)
  refine (congrArg _ (borelRingMap_of continuous_subtype_val val_smul_fixed n z)).trans ?_
  refine (borelRingMap_of _ _ n _).trans ((congrArg _ ?_).trans (map_zero _))
  refine Eq.trans ?_ h
  have hc : ∀ (g : G) (y : PUnit.{u + 1}), (fun _ : PUnit.{u + 1} => x) (g • y) =
      g • (fun _ : PUnit.{u + 1} => x) y :=
    fun g _ => (fixedAction_smul g x).symm
  have e := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
    (f := fun _ : PUnit.{u + 1} => x) (f' := (Subtype.val : MulAction.fixedPoints G X → X))
    (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) (B := ∅) (B' := ∅) (B'' := ∅)
    continuous_const hc continuous_subtype_val
    val_smul_fixed continuous_const (equivariant_const x) (Set.subset_univ _) (Set.empty_subset _)
    (Set.subset_univ _) (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.id _) n
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) z).symm

omit [ContinuousConstSMul G X] in
/-- The restriction to the fixed point set with `s = t = 1` determines the restriction of a
homogeneous class. -/
theorem pairPull_eq_zero_of_fixedDehomogenize {n : ℕ} {z : BorelGroup p G X n}
    (h : fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n z) = 0) :
    pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
      val_smul_fixed (Set.empty_subset _) n z = 0 := by
  refine injective_dehomogenize_of W hG fixedAction_smul n ?_
  dsimp only
  rw [map_zero, map_zero]
  exact (congrArg _ (borelRingMap_of continuous_subtype_val val_smul_fixed n z)).symm.trans h

variable [ParacompactSpace X] (hX : Finitistic X) {N : ℕ}
  (hN : ∀ i > N, Subsingleton (PairGroup (ZMod p) X ∅ i)) (g : G)
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

include hX hN in
/-- **Classes that vanish on the fixed point set are annihilated by a power of `t`.** -/
theorem TTorsion.of_restrict_eq_zero {n : ℕ} {z : BorelGroup p G X n}
    (h : pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
      val_smul_fixed (Set.empty_subset _) n z = 0) : TTorsion p hG g hg (∅ : Set X) z := by
  have key : ∀ (j n : ℕ) (z : BorelGroup p G X n), N < 2 * j + n →
      pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
        val_smul_fixed (Set.empty_subset _) n z = 0 → TTorsion p hG g hg (∅ : Set X) z := by
    intro j
    induction j with
    | zero =>
      intro n z hn h
      have hz : z = 0 := (bijective_pairPull_fixed hG hX isClosed_empty
        (smul_empty_subset (G := G)) hN n (by omega)).1 (h.trans (map_zero _).symm)
      rw [hz]
      exact .zero n
    | succ j ih =>
      intro n z hn h
      refine .step z (ih _ _ (by omega) ?_)
      refine (pairPull_act _ _ _ _ _ _).trans ?_
      rw [h, map_zero]
  exact key (N + 1) n z (by omega) h

end TopComb.CechBorel
