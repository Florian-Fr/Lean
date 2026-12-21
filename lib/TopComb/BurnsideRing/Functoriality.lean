module

public import TopComb.BurnsideRing.Basic

/-!
# Restriction and fixed points for Burnside rings

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV(2.12) and IV(2.13), for finite groups.

* `ResGSet α S`: a `G₂`-set `S` viewed as a `G₁`-set along `α : G₁ →* G₂`;
  `BurnsideRing.res α : A(G₂) →+* A(G₁)` with `res α [S] = [res_α S]` (`res_classOf`) and
  `φ_K (res α x) = φ_{α(K)} x` (`mark_res`).
* `WeylFixed H S`: the fixed point set `S^H` as a set with an action of the Weyl group
  `WH = NH/H`; `BurnsideRing.fixedPointHom H : A(G) →+* A(WH)` with
  `fixedPointHom H [S] = [S^H]` (`fixedPointHom_classOf`) and `φ_L (φ^H x) = φ_{L̃} x` for the
  preimage `L̃ ≤ NH` of `L ≤ WH` (`mark_fixedPointHom`).
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

/-! ### Restriction along a homomorphism -/

section Restriction

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- A `G₂`-set viewed as a `G₁`-set along `α : G₁ →* G₂`. -/
def ResGSet (_α : G₁ →* G₂) (S : Type*) : Type _ := S

namespace ResGSet

variable (α : G₁ →* G₂) (S : Type*) [MulAction G₂ S]

instance : MulAction G₁ (ResGSet α S) := MulAction.compHom S α

instance [Finite S] : Finite (ResGSet α S) := inferInstanceAs (Finite S)

/-- The identification of the underlying sets. -/
def toFun : ResGSet α S ≃ S := Equiv.refl S

lemma smul_def (g : G₁) (s : ResGSet α S) : g • s = (toFun α S).symm (α g • toFun α S s) := rfl

/-- `(res_α S)^K = S^{α(K)}`. -/
theorem card_fixedPointsSet (K : Subgroup G₁) :
    Nat.card (fixedPointsSet K (ResGSet α S)) = Nat.card (fixedPointsSet (K.map α) S) := by
  refine Nat.card_congr ((toFun α S).subtypeEquiv fun s => ?_)
  simp only [mem_fixedPointsSet_iff, Subgroup.mem_map]
  constructor
  · rintro h _ ⟨k, hk, rfl⟩
    exact h k hk
  · intro h k hk
    exact h _ ⟨k, hk, rfl⟩

end ResGSet

variable [Finite G₁] [Finite G₂]

namespace BurnsideRing

lemma mark_comp_lift_res (α : G₁ →* G₂) (K : Subgroup G₁) :
    (mark K).toAddMonoidHom.comp (lift fun o => classOf (ResGSet α (G₂ ⧸ o.out))) =
      (mark (K.map α)).toAddMonoidHom :=
  addHom_ext fun o => by
    rw [AddMonoidHom.comp_apply, lift_orbitClass]
    change mark K (classOf _) = mark _ (orbitClass o)
    rw [mark_classOf, mark_orbitClass, ResGSet.card_fixedPointsSet, markBasis]

/-- **IV(2.12)** for finite groups: restriction `α^* : A(G₂) → A(G₁)` along `α : G₁ →* G₂`,
`[S] ↦ [res_α S]`. -/
def res (α : G₁ →* G₂) : BurnsideRing G₂ →+* BurnsideRing G₁ :=
  ringHomOfMarks (lift fun o => classOf (ResGSet α (G₂ ⧸ o.out))) (fun K => K.map α)
    fun K x => DFunLike.congr_fun (mark_comp_lift_res α K) x

/-- The marks of a restriction: `φ_K(α^* x) = φ_{α(K)}(x)`. -/
@[simp] theorem mark_res (α : G₁ →* G₂) (K : Subgroup G₁) (x : BurnsideRing G₂) :
    mark K (res α x) = mark (K.map α) x :=
  DFunLike.congr_fun (mark_comp_lift_res α K) x

/-- Restriction of a class is the class of the restricted `G`-set. -/
@[simp] theorem res_classOf (α : G₁ →* G₂) (S : Type*) [MulAction G₂ S] [Finite S] :
    res α (classOf S) = classOf (ResGSet α S) :=
  ext_mark fun K => by
    rw [mark_res, mark_classOf, mark_classOf, ResGSet.card_fixedPointsSet]

end BurnsideRing

end Restriction

/-! ### Fixed points as a Weyl group set -/

section FixedPoints

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The fixed point set `S^H` of a `G`-set, with the action of the Weyl group `WH = NH/H`. -/
def WeylFixed (S : Type*) [MulAction G S] : Type _ := fixedPointsSet H S

namespace WeylFixed

variable (S : Type*) [MulAction G S]

lemma smul_mem (n : Subgroup.normalizer (H : Set G)) (s : fixedPointsSet H S) :
    (n : G) • (s : S) ∈ fixedPointsSet H S := by
  rw [mem_fixedPointsSet_iff]
  intro h hh
  have hn : (n : G)⁻¹ * h * n ∈ H := by
    have := (Subgroup.mem_normalizer_iff'' (H := H)).mp n.2 h
    simpa [mul_assoc] using (this.mp hh)
  calc h • (n : G) • (s : S) = (n : G) • ((n : G)⁻¹ * h * n) • (s : S) := by
        simp [mul_smul]
    _ = (n : G) • (s : S) := by rw [(mem_fixedPointsSet_iff.mp s.2) _ hn]

/-- The action of the normalizer `NH` on `S^H`. -/
def normalizerHom : Subgroup.normalizer (H : Set G) →* Equiv.Perm (fixedPointsSet H S) where
  toFun n :=
    { toFun := fun s => ⟨(n : G) • (s : S), smul_mem H S n s⟩
      invFun := fun s => ⟨(n : G)⁻¹ • (s : S), smul_mem H S n⁻¹ s⟩
      left_inv := fun _ => Subtype.ext (inv_smul_smul _ _)
      right_inv := fun _ => Subtype.ext (smul_inv_smul _ _) }
  map_one' := Equiv.ext fun _ => Subtype.ext (one_smul _ _)
  map_mul' n m := Equiv.ext fun s => Subtype.ext (mul_smul (n : G) (m : G) (s : S))

/-- The action of `WH = NH/H` on `S^H`. -/
def weylHom : H.WeylGroup →* Equiv.Perm (fixedPointsSet H S) :=
  H.normalizerQuotientLift (normalizerHom H S) fun _ hn =>
    Equiv.ext fun s => Subtype.ext ((mem_fixedPointsSet_iff.mp s.2) _ hn)

instance : MulAction H.WeylGroup (WeylFixed H S) :=
  MulAction.compHom (fixedPointsSet H S) (weylHom H S)

instance [Finite S] : Finite (WeylFixed H S) := inferInstanceAs (Finite (fixedPointsSet H S))

/-- The identification of `WeylFixed H S` with the subset `S^H`. -/
def toSub : WeylFixed H S ≃ fixedPointsSet H S := Equiv.refl _

end WeylFixed

/-- The preimage `L̃ ≤ NH ≤ G` of a subgroup `L` of the Weyl group `WH = NH/H`. -/
def weylPreimage (L : Subgroup H.WeylGroup) : Subgroup G :=
  (L.comap H.normalizerQuotientMk).map (Subgroup.normalizer (H : Set G)).subtype

lemma le_weylPreimage (L : Subgroup H.WeylGroup) : H ≤ weylPreimage H L := by
  intro h hh
  refine ⟨⟨h, Subgroup.le_normalizer hh⟩, ?_, rfl⟩
  show H.normalizerQuotientMk ⟨h, Subgroup.le_normalizer hh⟩ ∈ L
  rw [(H.normalizerQuotientMk_eq_one_iff _).mpr hh]
  exact L.one_mem

namespace WeylFixed

variable (S : Type*) [MulAction G S]

/-- `(S^H)^L = S^{L̃}` for a subgroup `L` of the Weyl group. -/
theorem card_fixedPointsSet (L : Subgroup H.WeylGroup) :
    Nat.card (fixedPointsSet L (WeylFixed H S)) =
      Nat.card (fixedPointsSet (weylPreimage H L) S) := by
  refine Nat.card_congr
    { toFun := fun s => ⟨(toSub H S s.1).1, fun g hg => ?_⟩
      invFun := fun s => ⟨(toSub H S).symm ⟨s.1, fun h hh => s.2 h (le_weylPreimage H L hh)⟩,
        fun w hw => ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · obtain ⟨n, hn, rfl⟩ := hg
    have := s.2 _ hn
    exact congrArg Subtype.val this
  · obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
    exact Subtype.ext (s.2 _ ⟨n, hw, rfl⟩)

end WeylFixed

variable [Finite G]

namespace BurnsideRing

lemma mark_comp_lift_fixed (L : Subgroup H.WeylGroup) :
    (mark L).toAddMonoidHom.comp (lift fun o => classOf (WeylFixed H (G ⧸ o.out))) =
      (mark (weylPreimage H L)).toAddMonoidHom :=
  addHom_ext fun o => by
    rw [AddMonoidHom.comp_apply, lift_orbitClass]
    change mark L (classOf _) = mark _ (orbitClass o)
    rw [mark_classOf, mark_orbitClass, WeylFixed.card_fixedPointsSet, markBasis]

/-- **IV(2.13)** for finite groups: the fixed point homomorphism `φ^H : A(G) → A(WH)`,
`[S] ↦ [S^H]`. -/
def fixedPointHom : BurnsideRing G →+* BurnsideRing H.WeylGroup :=
  ringHomOfMarks (lift fun o => classOf (WeylFixed H (G ⧸ o.out))) (weylPreimage H)
    fun L x => DFunLike.congr_fun (mark_comp_lift_fixed H L) x

/-- The marks of `φ^H x`: `φ_L(φ^H x) = φ_{L̃}(x)`, `L̃` the preimage of `L` in `NH`. -/
@[simp] theorem mark_fixedPointHom (L : Subgroup H.WeylGroup) (x : BurnsideRing G) :
    mark L (fixedPointHom H x) = mark (weylPreimage H L) x :=
  DFunLike.congr_fun (mark_comp_lift_fixed H L) x

/-- The fixed point homomorphism sends `[S]` to `[S^H]`. -/
@[simp] theorem fixedPointHom_classOf (S : Type*) [MulAction G S] [Finite S] :
    fixedPointHom H (classOf S) = classOf (WeylFixed H S) :=
  ext_mark fun L => by
    rw [mark_fixedPointHom, mark_classOf, mark_classOf, WeylFixed.card_fixedPointsSet]

end BurnsideRing

end FixedPoints

end TopComb

end
