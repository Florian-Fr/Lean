module

public import TopComb.EulerCharacteristicBundles.ProductFormula
public import TopComb.EulerCharacteristic.TorusAction
public import TopComb.EulerCharacteristic.Additivity
public import TopComb.TransformationGroups.OrbitSpace

@[expose] public section

/-!
# Euler characteristics of associated bundles for a torus

Let the torus `T` act on compact Hausdorff spaces `V` and `F`, freely off the closed invariant set
`V₀ ⊆ V`, and with finitely many isotropy groups on both. Then

`χ((V × F)/T, (V₀ × F)/T) = χ(V/T, V₀/T) · χ(F)`  (`eulerChar_orbit_prod_of_torus`).

Since `T` is commutative, it acts on `(V × F)/T` by `t · [v, f] = [v, t f]`. Off `(V₀ × F)/T` the
fixed point set of this action is `V/T × F^T`, which is also the fixed point set of the action of
`T` on the second factor of `V/T × F`; and passing to the fixed points of a torus does not change
Euler characteristics.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

section Torus

variable {T : Type*} [Group T] [TopologicalSpace T] {k : ℕ}

/-- **Fixed points of a group isomorphic to a torus**: the Euler characteristic of a pair does not
change on passing to the fixed points. -/
theorem Cech.eulerChar_fixedPoints_of_torus (c : T ≃ₜ* (Fin k → Circle)) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction T X] [ContinuousSMul T X]
    (hfin : (range fun x : X => stabilizer T x).Finite) {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : T, g • A ⊆ A) (h : CohomologyFG X A intCoeff.{u}) :
    Cech.eulerChar (fixedPoints T X) (Subtype.val ⁻¹' A) = Cech.eulerChar X A := by
  let f : (Fin k → Circle) →* T := c.symm.toMulEquiv.toMonoidHom
  have hf : Continuous f := c.symm.continuous
  let _ : MulAction (Fin k → Circle) X := MulAction.compHom X f
  have hsm : ∀ (z : Fin k → Circle) (x : X), z • x = f z • x := fun _ _ => rfl
  have : ContinuousSMul (Fin k → Circle) X :=
    ⟨(hf.comp continuous_fst).smul continuous_snd⟩
  have hst : ∀ x : X, stabilizer (Fin k → Circle) x = (stabilizer T x).comap f := fun _ => rfl
  have hfix : fixedPoints (Fin k → Circle) X = fixedPoints T X := by
    ext x
    refine ⟨fun hx t => ?_, fun hx z => hx (f z)⟩
    have := hx (c t)
    rw [hsm] at this
    rwa [show f (c t) = t from c.symm_apply_apply t] at this
  have hfin' : (range fun x : X => stabilizer (Fin k → Circle) x).Finite := by
    refine (hfin.image fun S => S.comap f).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, (hst x).symm⟩
  rw [← (eulerChar_fixedPoints_torus hfin' hAc (fun z => hA (f z)) h).2]
  exact (eulerChar_eq_of_homeomorph (Homeomorph.setCongr hfix) (by ext; rfl)).symm

end Torus

/-- The fixed point set of an action by continuous maps on a Hausdorff space is closed. -/
theorem isClosed_fixedPoints_of_continuousConstSMul (T X : Type*) [Group T] [TopologicalSpace X]
    [T2Space X] [MulAction T X] [ContinuousConstSMul T X] : IsClosed (fixedPoints T X) := by
  have : fixedPoints T X = ⋂ t : T, {x | t • x = x} := by
    ext x
    simp [mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun t => isClosed_eq (continuous_const_smul t) continuous_id

section Commutative

variable {T : Type*} [Group T] (hc : ∀ a b : T, a * b = b * a) (V F : Type u) [MulAction T V]
  [MulAction T F]

/-- **The action on `(V × F)/T` through the second factor**, `t · [v, f] = [v, t f]`, for a
commutative group `T`. -/
@[implicit_reducible]
def secondFactorAction : MulAction T (orbitRel.Quotient T (V × F)) where
  smul t := Quotient.map (fun x => (x.1, t • x.2)) fun a b hab => by
    obtain ⟨s, rfl⟩ := hab
    refine ⟨s, Prod.ext rfl ?_⟩
    change s • t • b.2 = t • s • b.2
    rw [← mul_smul, ← mul_smul, hc]
  one_smul q := by
    induction q using Quotient.inductionOn with | h x => ?_
    exact congrArg (Quotient.mk _) (Prod.ext rfl (one_smul T x.2))
  mul_smul a b q := by
    induction q using Quotient.inductionOn with | h x => ?_
    exact congrArg (Quotient.mk _) (Prod.ext rfl (mul_smul a b x.2))

/-- The formula `t · [v, f] = [v, t f]`. -/
theorem secondFactorAction_smul_mk (t : T) (x : V × F) :
    letI := secondFactorAction hc V F
    t • (Quotient.mk (orbitRel T (V × F)) x) = Quotient.mk (orbitRel T (V × F)) (x.1, t • x.2) :=
  rfl

/-- **The isotropy groups of the action through the second factor**: that of `[v, f]` is generated
by the isotropy groups of `v` and `f`. -/
theorem stabilizer_secondFactorAction (v : V) (f : F) :
    letI := secondFactorAction hc V F
    stabilizer T (Quotient.mk (orbitRel T (V × F)) (v, f)) = stabilizer T v ⊔ stabilizer T f := by
  let _ := secondFactorAction hc V F
  refine le_antisymm (fun s hs => ?_) (sup_le (fun s hs => ?_) fun s hs => ?_)
  · obtain ⟨t, ht⟩ : ∃ t : T, t • (v, f) = (v, s • f) := Quotient.exact hs
    have h₁ : t • v = v := congrArg Prod.fst ht
    have h₂ : t • f = s • f := congrArg Prod.snd ht
    have h₃ : t⁻¹ * s ∈ stabilizer T f := by
      rw [mem_stabilizer_iff, mul_smul, ← h₂, inv_smul_smul]
    have := mul_mem (Subgroup.mem_sup_left (T := stabilizer T f) (mem_stabilizer_iff.2 h₁))
      (Subgroup.mem_sup_right (S := stabilizer T v) h₃)
    simpa using this
  · refine Quotient.sound ⟨s, Prod.ext ?_ rfl⟩
    exact hs
  · exact congrArg (Quotient.mk _) (Prod.ext rfl hs)

/-- The action through the second factor has finitely many isotropy groups if the two given actions
have. -/
theorem finite_range_stabilizer_secondFactorAction
    (hV : (range fun v : V => stabilizer T v).Finite)
    (hF : (range fun f : F => stabilizer T f).Finite) :
    letI := secondFactorAction hc V F
    (range fun q : orbitRel.Quotient T (V × F) => stabilizer T q).Finite := by
  let _ := secondFactorAction hc V F
  refine (hV.image2 (fun A B => A ⊔ B) hF).subset ?_
  rintro _ ⟨q, rfl⟩
  induction q using Quotient.inductionOn with | h x => ?_
  exact ⟨_, ⟨x.1, rfl⟩, _, ⟨x.2, rfl⟩, (stabilizer_secondFactorAction hc V F x.1 x.2).symm⟩

variable [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [TopologicalSpace V]
  [TopologicalSpace F] [CompactSpace V] [CompactSpace F] [T2Space V] [T2Space F]
  [ContinuousSMul T V] [ContinuousSMul T F]

omit [IsTopologicalGroup T] [CompactSpace T] [CompactSpace V] [CompactSpace F] [T2Space V]
  [T2Space F] in
/-- The action through the second factor is continuous. -/
theorem continuousSMul_secondFactorAction :
    letI := secondFactorAction hc V F
    ContinuousSMul T (orbitRel.Quotient T (V × F)) := by
  let _ := secondFactorAction hc V F
  refine ⟨?_⟩
  have hq : IsQuotientMap (Prod.map id (Quotient.mk (orbitRel T (V × F))) :
      T × (V × F) → T × orbitRel.Quotient T (V × F)) :=
    (IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
  refine hq.continuous_iff.2 ?_
  exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.smul (continuous_snd.comp continuous_snd)))

/-- **The fixed part of the bundle `(V × F)/T`**: the map `V/T × F^T → (V × F)/T`,
`([v], f) ↦ [v, f]`. -/
def fixedFactorMap (x : orbitRel.Quotient T V × fixedPoints T F) : orbitRel.Quotient T (V × F) :=
  Quotient.lift (fun v : V => Quotient.mk (orbitRel T (V × F)) (v, (x.2 : F))) (fun a b hab => by
    obtain ⟨t, rfl⟩ := hab
    exact Quotient.sound ⟨t, Prod.ext rfl (x.2.2 t)⟩) x.1

omit [CompactSpace V] [CompactSpace F] [T2Space V] [T2Space F] [ContinuousSMul T F]
  [IsTopologicalGroup T] [CompactSpace T] in
/-- The map `([v], f) ↦ [v, f]` is continuous. -/
theorem continuous_fixedFactorMap : Continuous (fixedFactorMap (T := T) V F) := by
  have hq : IsQuotientMap (Prod.map (Quotient.mk (orbitRel T V)) id :
      V × fixedPoints T F → orbitRel.Quotient T V × fixedPoints T F) :=
    (MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id).isQuotientMap
  refine hq.continuous_iff.2 ?_
  exact continuous_quotient_mk'.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

omit [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [TopologicalSpace V]
  [TopologicalSpace F] [CompactSpace V] [CompactSpace F] [T2Space V] [T2Space F]
  [ContinuousSMul T V] [ContinuousSMul T F] in
/-- The map `([v], f) ↦ [v, f]` is injective. -/
theorem injective_fixedFactorMap : Function.Injective (fixedFactorMap (T := T) V F) := by
  rintro ⟨a, f⟩ ⟨b, f'⟩ h
  induction a using Quotient.inductionOn with | h v => ?_
  induction b using Quotient.inductionOn with | h v' => ?_
  obtain ⟨t, ht⟩ : ∃ t : T, t • (v', (f' : F)) = (v, (f : F)) := Quotient.exact h
  have h₁ : t • v' = v := congrArg Prod.fst ht
  have h₂ : t • (f' : F) = f := congrArg Prod.snd ht
  exact Prod.ext (Quotient.sound ⟨t, h₁⟩) (Subtype.ext (h₂.symm.trans (f'.2 t)))

include hc in
omit [IsTopologicalGroup T] in
/-- **The Euler characteristic of an associated bundle for a torus**: let the torus `T` act on the
compact Hausdorff spaces `V` and `F` with finitely many isotropy groups, freely off the closed
invariant set `V₀ ⊆ V`. If `F` and the orbit spaces `V/T` and `V₀/T` are Euclidean neighbourhood
retracts and the pair `((V × F)/T, (V₀ × F)/T)` is of finite type, then
`χ((V × F)/T, (V₀ × F)/T) = χ(V/T, V₀/T) χ(F)`. -/
theorem eulerChar_orbit_prod_of_torus {k : ℕ} (c : T ≃ₜ* (Fin k → Circle)) {V₀ : Set V}
    (hV₀ : IsClosed V₀) (hinv : ∀ t : T, t • V₀ ⊆ V₀)
    (hfree : ∀ v ∉ V₀, ∀ t : T, t • v = v → t = 1)
    (hV : (range fun v : V => stabilizer T v).Finite)
    (hF : (range fun f : F => stabilizer T f).Finite) (hFE : IsENR F)
    (hE : IsENR (orbitRel.Quotient T V)) (hE₀ : IsENR ↥(Quotient.mk (orbitRel T V) '' V₀))
    (h : CohomologyFG (orbitRel.Quotient T (V × F))
      (Quotient.mk (orbitRel T (V × F)) '' (Prod.fst ⁻¹' V₀)) intCoeff.{u}) :
    Cech.eulerChar (orbitRel.Quotient T (V × F))
        (Quotient.mk (orbitRel T (V × F)) '' (Prod.fst ⁻¹' V₀)) =
      Cech.eulerChar (orbitRel.Quotient T V) (Quotient.mk (orbitRel T V) '' V₀) *
        Cech.eulerChar F ∅ := by
  let Q := orbitRel.Quotient T V
  let Z := orbitRel.Quotient T (V × F)
  let Q₀ : Set Q := Quotient.mk (orbitRel T V) '' V₀
  let Z₀ : Set Z := Quotient.mk (orbitRel T (V × F)) '' (Prod.fst ⁻¹' V₀)
  have hQ₀ : IsClosed Q₀ := isClosed_image_mk hV₀ hinv
  have hinv' : ∀ t : T, t • (Prod.fst ⁻¹' V₀ : Set (V × F)) ⊆ Prod.fst ⁻¹' V₀ := by
    rintro t _ ⟨x, hx, rfl⟩
    exact hinv t ⟨x.1, hx, rfl⟩
  have hZ₀ : IsClosed Z₀ := isClosed_image_mk (hV₀.preimage continuous_fst) hinv'
  have : T2Space Q := t2Space_orbitRel_quotient
  have : T2Space Z := t2Space_orbitRel_quotient
  -- the action on `V/T × F` through the second factor
  let _ : MulAction T Q :=
    { smul := fun _ q => q, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul T Q := ⟨continuous_snd⟩
  have hfin₁ : (range fun x : Q × F => stabilizer T x).Finite := by
    refine hF.subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨x.2, ?_⟩
    ext t
    exact ⟨fun ht => Prod.ext rfl ht, fun ht => congrArg Prod.snd ht⟩
  obtain ⟨h₁, h₂⟩ := IsENR.eulerChar_prod_pair hE hFE hQ₀ hE₀
  have h₃ := eulerChar_fixedPoints_of_torus c hfin₁ (hQ₀.prod isClosed_univ)
    (by rintro t _ ⟨x, hx, rfl⟩; exact ⟨hx.1, mem_univ _⟩) h₁
  -- the action on `(V × F)/T` through the second factor
  let _ := secondFactorAction hc V F
  have : ContinuousSMul T Z := continuousSMul_secondFactorAction hc V F
  have h₄ := eulerChar_fixedPoints_of_torus (X := Z) c
    (finite_range_stabilizer_secondFactorAction hc V F hV hF) hZ₀ (by
      rintro t _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(x.1, t • x.2), hx, rfl⟩) h
  -- the comparison of the fixed point sets
  let j : fixedPoints T (Q × F) → Q × fixedPoints T F := fun x =>
    (x.1.1, ⟨x.1.2, fun t => congrArg Prod.snd (x.2 t)⟩)
  have hj : Continuous j := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have hji : Function.Injective j := fun x y hxy =>
    Subtype.ext (Prod.ext (congrArg (fun z : Q × fixedPoints T F => z.1) hxy)
      (congrArg (fun z : Q × fixedPoints T F => (z.2 : F)) hxy))
  have hfix : ∀ x : Q × fixedPoints T F, fixedFactorMap V F x ∈ fixedPoints T Z := by
    rintro ⟨q, f⟩ t
    induction q using Quotient.inductionOn with | h v => ?_
    exact congrArg (Quotient.mk _) (Prod.ext rfl (f.2 t))
  let g : fixedPoints T (Q × F) → fixedPoints T Z := fun x => ⟨fixedFactorMap V F (j x), hfix _⟩
  have hg : Continuous g := ((continuous_fixedFactorMap V F).comp hj).subtype_mk _
  have hgi : Function.Injective g := fun x y hxy =>
    hji (injective_fixedFactorMap V F (congrArg Subtype.val hxy))
  have hpre : g ⁻¹' (Subtype.val ⁻¹' Z₀) = Subtype.val ⁻¹' (Q₀ ×ˢ (univ : Set F)) := by
    ext ⟨⟨q, f⟩, hx⟩
    induction q using Quotient.inductionOn with | h v => ?_
    refine (mk_mem_image_mk_iff hinv' (x := (v, f))).trans ?_
    refine (mk_mem_image_mk_iff hinv (x := v)).symm.trans ?_
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  have hcov : range g ∪ Subtype.val ⁻¹' Z₀ = univ := by
    refine eq_univ_of_forall fun ⟨q, hq⟩ => ?_
    induction q using Quotient.inductionOn with | h x => ?_
    by_cases hx : x.1 ∈ V₀
    · exact Or.inr ⟨x, hx, rfl⟩
    · have hbot : stabilizer T x.1 = ⊥ :=
        (Subgroup.eq_bot_iff_forall _).2 fun t ht => hfree x.1 hx t ht
      have hst := stabilizer_secondFactorAction hc V F x.1 x.2
      rw [hbot, bot_sup_eq] at hst
      have hf : x.2 ∈ fixedPoints T F := fun t => by
        have ht : t ∈ stabilizer T (Quotient.mk (orbitRel T (V × F)) (x.1, x.2)) := hq t
        rw [hst] at ht
        exact ht
      exact Or.inl ⟨⟨(Quotient.mk _ x.1, x.2), fun t => Prod.ext rfl (hf t)⟩, Subtype.ext rfl⟩
  have : CompactSpace (fixedPoints T (Q × F)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedPoints_of_continuousConstSMul T _).isCompact
  have : CompactSpace (fixedPoints T Z) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedPoints_of_continuousConstSMul T _).isCompact
  have h₅ := eulerChar_eq_of_relHomeomorph hg (hZ₀.preimage continuous_subtype_val) hcov
    hgi.injOn
  rw [hpre] at h₅
  exact h₄.symm.trans (h₅.symm.trans (h₃.trans h₂))

end Commutative

end TopComb
