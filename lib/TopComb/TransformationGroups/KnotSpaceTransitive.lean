module

public import TopComb.TransformationGroups.KnotSpacePush
public import TopComb.TransformationGroups.KnotSpaceBoundary

/-!
# Equivalence of the locally smooth actions over a contractible three-manifold

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.10.3 (p. 285), last assertion. Let `X` be a compact contractible 3-manifold with boundary
`B`, and `A ⊆ B` a finite set. The locally smooth `O(n)`-spaces over `X` with isotropy groups `O(n)`
on `A`, `O(n - 1)` on `B - A` and `O(n - 2)` on `X - B` are all equivalent as `O(n)`-spaces, by
equivalences over homeomorphisms of `X`
(`TopComb.BoundaryCollar.exists_equivariantHomeomorph_points`).

The proof. A homeomorphism `φ` of `B` with `φ(A) = A` carries the meridian at `a` to the meridian at
`φ(a)`, up to a sign `s_a` which does not depend on the space
(`TopComb.BoundaryCollar.exists_unit_circlePairing_comp`). The relation between the meridians
shows that the family of signs of a space is carried to the family of signs of the space pulled back
by an extension of `φ`, up to one common sign
(`TopComb.BoundaryCollar.exists_unit_values_comp`). Each permutation of `A` is induced by a
homeomorphism isotopic to the identity, which extends over `X`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, pp. 285–286.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace TauCeti Module Matrix MulAction

namespace TopComb

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Signs -/

section Signs

variable {A : Type*} [Fintype A]

/-- Two families of signs with the same sum differ by a permutation. -/
theorem exists_perm_signs {v v' : A → ℤˣ} (hv : ∑ a, (v a : ℤ) = ∑ a, (v' a : ℤ)) :
    ∃ τ : Equiv.Perm A, ∀ a, v' (τ a) = v a := by
  classical
  have h₁ : Fintype.card {a // v a = -1} = Fintype.card {a // v' a = -1} := by
    rw [sum_units_eq, sum_units_eq] at hv
    rw [Fintype.card_subtype, Fintype.card_subtype]
    lia
  let e₁ : {a // v a = -1} ≃ {a // v' a = -1} := Fintype.equivOfCardEq h₁
  have h₂ : Fintype.card {a // ¬v a = -1} = Fintype.card {a // ¬v' a = -1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h₁]
  let e₂ : {a // ¬v a = -1} ≃ {a // ¬v' a = -1} := Fintype.equivOfCardEq h₂
  refine ⟨Equiv.subtypeCongr e₁ e₂, fun a => ?_⟩
  by_cases ha : v a = -1
  · rw [ha, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun x => v x = -1) ha]
    exact (e₁ ⟨a, ha⟩).2
  · rw [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg (p := fun x => v x = -1) ha]
    exact ((Int.units_eq_one_or _).resolve_right (e₂ ⟨a, ha⟩).2).trans
      ((Int.units_eq_one_or _).resolve_right ha).symm

/-- **Signs which respect the relation are constant**: if `∑ t_a w_{τ(a)} = 0` for all families of
integers `w` with sum zero, then all `t_a` are equal. -/
theorem eq_of_sum_eq_zero {t : A → ℤˣ} (τ : Equiv.Perm A)
    (h : ∀ w : A → ℤ, ∑ a, w a = 0 → ∑ a, (t a : ℤ) * w (τ a) = 0) (a b : A) : t a = t b := by
  classical
  have h₁ := h (fun x => (if x = τ a then 1 else 0) - if x = τ b then 1 else 0) (by simp)
  simp only [EmbeddingLike.apply_eq_iff_eq, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h₁
  exact Units.ext (sub_eq_zero.1 h₁)

end Signs

/-! ### The space of Gram matrices pulled back by a homeomorphism -/

/-- **Pullback of `W(S)` by a homeomorphism** `Φ` of `X` is equivalent to `W(S)` over `Φ`. -/
theorem GramSpace.exists_equivariantHomeomorph_comp {X : Type} [TopologicalSpace X] {n : ℕ}
    (hn : 2 ≤ n) (S : C(X, gramCone)) (Φ : X ≃ₜ X) :
    ∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ)
      (GramSpace hn (S.comp (Φ : C(X, X)))) (GramSpace hn S),
      ∀ p, Pullback.fst _ (θ p) = Φ (Pullback.fst _ p) := by
  let f := GramSpace.baseMap hn S (Φ : C(X, X))
  have hf : IsOpenEmbedding f := GramSpace.isOpenEmbedding_baseMap hn S Φ.isOpenEmbedding
  have hs : Surjective f := fun p => ⟨GramSpace.mk (Φ.symm (Pullback.fst _ p))
    (Pullback.snd _ p) (by
    rw [GramSpace.pairGram_snd]
    exact congrArg (fun x => (S x).1) (Φ.apply_symm_apply _).symm),
    Pullback.ext (Φ.apply_symm_apply _) rfl⟩
  let F := hf.toHomeomorphOfSurjective hs
  exact ⟨{ toEquiv := F.toEquiv
           continuous_toFun := F.continuous
           continuous_invFun := F.symm.continuous
           map_smul' := fun g p => rfl }, fun p => rfl⟩

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {A : Set B} (hA : IsClosed A)

/-- The restriction to `B - A` of a homeomorphism `φ` of `B` with `φ(A) = A`. -/
def complMap (φ : B ≃ₜ B) (hφ : ∀ b, φ b ∈ A ↔ b ∈ A) : C(complOpens hA, complOpens hA) :=
  ⟨fun b => ⟨φ b, fun h => b.2 ((hφ b).1 h)⟩, by fun_prop⟩

/-- **Meridians are natural up to sign**: let `φ` be a homeomorphism of `B` with `φ(A) = A`, and let
`A` be locally flat at `a`. There is a sign `u` such that `⟨γ ∘ φ, μ_a⟩ = u ⟨γ, μ_{φ(a)}⟩` for all
maps `γ : B - A → S¹`. -/
theorem exists_unit_circlePairing_comp {k : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
    (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
    (φ : B ≃ₜ B) (hφ : ∀ b, φ b ∈ A ↔ b ∈ A) {a a' : A} (ha' : (a' : B) = φ a)
    (ha : IsLocallyFlatAt k A (a : B)) : ∃ u : ℤˣ, ∀ γ : C(complOpens hA, Circle),
      circlePairing (γ.comp (complMap hA φ hφ)) (knotMeridian oB hA oA a) =
        u * circlePairing γ (knotMeridian oB hA oA a') := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨e, he, heA, hea⟩ := ha
  let e' : C(EuclideanSpace ℝ (Fin k) × ℂ, B) := (φ : C(B, B)).comp e
  have he' : IsOpenEmbedding e' := φ.isOpenEmbedding.comp he
  have heA' (p) : e' p ∈ A ↔ p.2 = 0 := (hφ _).trans (heA p)
  obtain ⟨g, hg, hgm⟩ := exists_meridian_eq oB finrank_euclideanSpace_fin hA oA
    finrank_euclideanSpace_fin rfl he heA 0 hea.symm
  obtain ⟨g', hg', hgm'⟩ := exists_meridian_eq oB finrank_euclideanSpace_fin hA oA
    finrank_euclideanSpace_fin rfl he' heA' 0 (a := a') (by rw [ha', ← hea]; rfl)
  obtain ⟨u, hu⟩ := exists_circlePairing_generator hg
  obtain ⟨u', hu'⟩ := exists_circlePairing_generator hg'
  refine ⟨u * u', fun γ => ?_⟩
  have h₁ : circlePairing (γ.comp (complMap hA φ hφ)) (knotMeridian oB hA oA a) =
      u * ((γ.comp (complMap hA φ hφ)).comp (linkingCircle hA e heA 0)).circleDegree :=
    (congrArg (circlePairing _) hgm).trans ((circlePairing_map _ _ _).trans (hu _))
  have h₂ : circlePairing γ (knotMeridian oB hA oA a') =
      u' * (γ.comp (linkingCircle hA e' heA' 0)).circleDegree :=
    (congrArg (circlePairing _) hgm').trans ((circlePairing_map _ _ _).trans (hu' _))
  rw [h₁, h₂, Units.val_mul, mul_assoc, ← mul_assoc (u' : ℤ), ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_mul]
  rfl

section Points

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 3))) ↥(range c.bottom)ᶜ]
  [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2))
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 0)) 0) {n : ℕ} (hn : 2 ≤ n)

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 3))) ↥(range c.bottom)ᶜ] in
include hA oB oA in
/-- **Homeomorphisms permute the values on the meridians, up to one sign.** Let `ε` be signs such
that the families of values `⟨γ, μ_a⟩` of the maps `γ : B - A → S¹` are the families `w` with
`∑ ε_a w_a = 0`. For a homeomorphism `φ` of `B` which induces the permutation `τ` of `A` there is a
sign `t` with `ε_a ⟨γ ∘ φ, μ_a⟩ = t ε_{τ(a)} ⟨γ, μ_{τ(a)}⟩` for all `γ` and `a`. -/
theorem exists_unit_values_comp [Fintype A] {ε : A → ℤˣ}
    (hε : ∀ w : A → ℤ, (∃ γ : C(complOpens hA, Circle),
      ∀ a, circlePairing γ (knotMeridian oB hA oA a) = w a) ↔ ∑ a, ε a * w a = 0)
    (φ : B ≃ₜ B) (hφ : ∀ b, φ b ∈ A ↔ b ∈ A) (τ : Equiv.Perm A) (hφτ : ∀ a : A, φ a = τ a) :
    ∃ t : ℤˣ, ∀ (γ : C(complOpens hA, Circle)) (a : A),
      ε a * circlePairing (γ.comp (complMap hA φ hφ)) (knotMeridian oB hA oA a) =
        t * (ε (τ a) * circlePairing γ (knotMeridian oB hA oA (τ a))) := by
  have := discreteTopology_of_chartedSpace_zero A
  have hε' (a : A) (m : ℤ) : (ε a : ℤ) * (ε a * m) = m := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  choose t ht using fun a => exists_unit_circlePairing_comp hA oB oA φ hφ (a := a) (a' := τ a)
    (hφτ a).symm (isLocallyFlatAt_points a)
  have hconst : ∀ a b, ε a * t a * ε (τ a) = ε b * t b * ε (τ b) := by
    refine eq_of_sum_eq_zero τ fun w hw => ?_
    obtain ⟨γ, hγ⟩ := (hε fun a => ε a * w a).2 (by simpa only [hε'] using hw)
    have h₁ := (hε _).1 ⟨γ.comp (complMap hA φ hφ), fun a => rfl⟩
    rw [← h₁]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ht, hγ, Units.val_mul, Units.val_mul]
    ring
  rcases isEmpty_or_nonempty A with hA₀ | ⟨⟨a₀⟩⟩
  · exact ⟨1, fun _ a => isEmptyElim a⟩
  refine ⟨ε a₀ * t a₀ * ε (τ a₀), fun γ a => ?_⟩
  rw [← hconst a a₀, ht, Units.val_mul, Units.val_mul]
  linear_combination (-(ε a * t a * circlePairing γ (knotMeridian oB hA oA (τ a))) : ℤ) *
    hε' (τ a) 1

include hA oB oA hn in
/-- **All locally smooth actions over a contractible 3-manifold are equivalent** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.10.3 (p. 285), last assertion): let `X`
be a compact contractible 3-manifold with boundary `B` and `A` a finite set of points of `B`. Any
two locally smooth `O(n)`-spaces over `X` with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on
`B - A` and `O(n)/O(n - 2)` on `X - B` are equivalent as `O(n)`-spaces, by an equivalence over a
homeomorphism of `X`. -/
theorem exists_equivariantHomeomorph_points [Finite A]
    {W : Type} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W)
    (hs : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W)
    {W' : Type} [TopologicalSpace W'] [T2Space W'] [MulAction (orthogonalGroup (Fin n) ℝ) W']
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W']
    (s' : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W') :
    ∃ (Φ : X ≃ₜ X) (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) W W'),
      ∀ w, s'.proj (θ w) = Φ (s.proj w) := by
  classical
  have := Fintype.ofFinite A
  have := discreteTopology_of_chartedSpace_zero A
  have := c.pathConnectedSpace_boundary oB hA oA
  have hinj := c.isClosedEmbedding_bottom.injective
  obtain ⟨ε, hε⟩ := c.exists_meridian_values_points oB hA oA
  have hε' (a : A) (m : ℤ) : (ε a : ℤ) * (ε a * m) = m := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  obtain ⟨S, h, he, hu⟩ := ((c.isLocallySmooth_iff oB hA oA hn s).1 hs).2
  obtain ⟨S', h', he', hu'⟩ := ((c.isLocallySmooth_iff oB hA oA hn s').1 hs').2
  choose u hu using hu
  choose u' hu' using hu'
  -- the families of signs `ε_a u_a` and `ε_a u'_a` have sum zero, hence differ by a permutation
  have hsum {S : C(X, gramCone)} (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
      {u : A → ℤˣ} (hu : ∀ a, u a = c.knotDegree hA oB oA h a) :
      ∑ a, ((ε a * u a : ℤˣ) : ℤ) = 0 := by
    rw [← (hε _).1 ⟨c.knotAngle hA h, fun a => rfl⟩]
    exact Finset.sum_congr rfl fun a _ => by rw [Units.val_mul, hu]; rfl
  obtain ⟨τ, hτ⟩ := exists_perm_signs ((hsum h hu).trans (hsum h' hu').symm)
  obtain ⟨φ, hφ, hφτ⟩ := exists_isotopicToId_perm (EuclideanSpace ℝ (Fin (0 + 2)))
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) τ
  obtain ⟨Φ, hΦ⟩ := c.exists_extend hφ
  have hφA (b : B) : φ b ∈ A ↔ b ∈ A := by
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have := hφτ (τ.symm ⟨φ b, hb⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [← φ.injective this]
      exact (τ.symm ⟨φ b, hb⟩).2
    · rw [hφτ ⟨b, hb⟩]
      exact (τ ⟨b, hb⟩).2
  have hΦB (x : X) : Φ x ∈ range c.bottom ↔ x ∈ range c.bottom := by
    refine ⟨fun ⟨b, hb⟩ => ⟨φ.symm b, Φ.injective ?_⟩, fun ⟨b, hb⟩ => ⟨φ b, by rw [← hΦ, hb]⟩⟩
    rw [hΦ, φ.apply_symm_apply, hb]
  have hΦA (x : X) : Φ x ∈ c.bottom '' A ↔ x ∈ c.bottom '' A := by
    constructor
    · rintro ⟨b, hb, hbx⟩
      refine ⟨φ.symm b, (hφA _).1 (by rwa [φ.apply_symm_apply]), Φ.injective ?_⟩
      rw [hΦ, φ.apply_symm_apply, hbx]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨φ b, (hφA b).2 hb, (hΦ b).symm⟩
  -- the invariants of the space pulled back by `Φ`
  have hS := h'.comap (Φ : C(X, X)) (fun x => (hΦA x).symm) fun x => (hΦB x).symm
  have hang : c.knotAngle hA hS = (c.knotAngle hA h').comp (complMap hA φ hφA) := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    change (S' (Φ (c.bottom x))).1.2 / (S' (Φ (c.bottom x))).1.1 =
      (S' (c.bottom (φ x))).1.2 / ((S' (c.bottom (φ x))).1.1 : ℂ)
    rw [hΦ]
  obtain ⟨t, ht⟩ := exists_unit_values_comp hA oB oA hε φ hφA τ hφτ
  have hd (a : A) : c.knotDegree hA oB oA hS a = t * c.knotDegree hA oB oA h a := by
    have h₁ : ε a * c.knotDegree hA oB oA hS a =
        t * (ε (τ a) * c.knotDegree hA oB oA h' (τ a)) := by
      rw [knotDegree, hang]
      exact ht _ a
    have h₂ : (ε (τ a) : ℤ) * u' (τ a) = ε a * u a := by exact_mod_cast hτ a
    rw [← hu', h₂] at h₁
    rw [← hu, ← hε' a (c.knotDegree hA oB oA hS a), h₁]
    linear_combination (t * u a : ℤ) * hε' a 1
  have hE : (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
      (gramSpaceOver hn _ (hS.knotStructure_eq (n := n))) := by
    refine (c.gramSpaceOver_equivalent_iff hA oB oA hn h hS).2 ?_
    rcases Int.units_eq_one_or t with h₁ | h₁
    · exact .inl fun a => by rw [hd, h₁, Units.val_one, one_mul]
    · exact .inr fun a => by rw [hd, h₁]; simp
  obtain ⟨θ₁, hθ₁⟩ := he.trans hE
  obtain ⟨θ₂, hθ₂⟩ := GramSpace.exists_equivariantHomeomorph_comp hn S' Φ
  obtain ⟨θ₃, hθ₃⟩ := he'.symm
  refine ⟨Φ, (θ₁.trans θ₂).trans θ₃, fun w => (hθ₃ _).trans ((hθ₂ _).trans ?_)⟩
  exact congrArg Φ (hθ₁ w)

include c hA oB oA hn in
/-- **All locally smooth actions over a contractible 3-manifold are equivalent**, for the images
`P = i(B)` and `Q = i(A)` of the boundary and of a finite set `A` under the bottom map `i` of a
collar (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.3 (p. 285)). -/
theorem exists_equivariantHomeomorph_points_along [Finite A] {i : C(B, X)} (hc : c.bottom = i)
    {P Q : Set X} (hP : range i = P) (hQ : i '' A = Q)
    {W : Type} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] (s : SpaceOver (knotStructure n P Q) W)
    (hs : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W)
    {W' : Type} [TopologicalSpace W'] [T2Space W'] [MulAction (orthogonalGroup (Fin n) ℝ) W']
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W'] (s' : SpaceOver (knotStructure n P Q) W')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W') :
    ∃ (Φ : X ≃ₜ X) (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) W W'),
      ∀ w, s'.proj (θ w) = Φ (s.proj w) := by
  subst hc hP hQ
  exact c.exists_equivariantHomeomorph_points hA oB oA hn s hs s' hs'

end Points

end BoundaryCollar

end TopComb
