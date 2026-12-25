module

public import TopComb.WreathSquare.AdditiveDegrees
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Maps of `(X × X × S^k)/±` that are injective in cohomology

Let `g : X → Y` be a map such that `g^* : Hᵖ(Y; 𝔽₂) → Hᵖ(X; 𝔽₂)` is injective for all `p`, for
spaces with finite dimensional cohomology groups. Then the induced map

`(X × X × S^k)/± → (Y × Y × S^k)/±`, `[x, y, s] ↦ [g x, g y, s]`

is injective in cohomology for every `k ≥ 0` (`pull_map_injective`). This is Corollary 3.8 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350, with `d = k + 1`.

Proof: the pullbacks of the elements of a homogeneous basis of `H*(Y)` are a part of such a basis of
`H*(X)`, and the induced map sends the basis `powerBasis` of the cohomology of the second space to a
part of the one of the first space.
-/

noncomputable section

namespace TopComb

open Topology Examples Module Height Height.DoubleCover
open TopComb.Postnikov (pull pull_comp)

namespace Height

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-- If `g^*` is injective, then every homogeneous basis of `H*(Y)` is mapped to a part of a
homogeneous basis of `H*(X)`. -/
theorem exists_basis_extension (g : C(X, Y)) (hg : ∀ p, Function.Injective (pull g R p)) :
    ∃ (I J : Type) (d : I → ℕ) (v : ∀ i, H X (d i)) (B : Basis I F (HRing X)) (d' : J → ℕ)
      (v' : ∀ j, H Y (d' j)) (B' : Basis J F (HRing Y)) (ε : J → I), Function.Injective ε ∧
      (∀ i, B i = cls (d i) (v i)) ∧ (∀ j, B' j = cls (d' j) (v' j)) ∧
      ∀ j, (⟨d (ε j), v (ε j)⟩ : Σ p, H X p) = ⟨d' j, pull g R (d' j) (v' j)⟩ := by
  let β p := Basis.ofVectorSpace F (H Y p)
  have h1 (p) : LinearIndependent F ((pull g R p).hom ∘ β p) :=
    (β p).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (hg p))
  have h2 (p) := (h1 p).linearIndepOn_id
  let γ p := Basis.extend (h2 p)
  have hγ (p) (x) : γ p x = x := Basis.extend_apply_self (h2 p) x
  refine ⟨Σ p, _, Σ p, _, Sigma.fst, fun i ↦ γ i.1 i.2, homogeneousBasis γ, Sigma.fst,
    fun j ↦ β j.1 j.2, homogeneousBasis β, fun j ↦ ⟨j.1, ⟨pull g R j.1 (β j.1 j.2),
      (h2 j.1).subset_extend _ ⟨j.2, rfl⟩⟩⟩, ?_, homogeneousBasis_apply γ,
    homogeneousBasis_apply β, fun j ↦ ?_⟩
  · rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain rfl : p = q := congrArg Sigma.fst h
    have h3 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
    exact congrArg (Sigma.mk p) ((h1 p).injective h3)
  · exact congrArg (Sigma.mk j.1) (hγ j.1 _)

/-- If `g^*` and `g'^*` are injective, then so is `(g × g')^*`, for spaces with finite dimensional
cohomology groups. -/
theorem pullRing_prodMap_injective (hX' : ∀ p, Module.Finite F (H X' p))
    (hY' : ∀ p, Module.Finite F (H Y' p)) (g : C(X, Y)) (g' : C(X', Y'))
    (hg : ∀ p, Function.Injective (pull g R p)) (hg' : ∀ p, Function.Injective (pull g' R p)) :
    Function.Injective (pullRing (g.prodMap g')) := by
  obtain ⟨I, J, d, v, B, d', v', B', ε, hε, hB, hB', h⟩ := exists_basis_extension g hg
  obtain ⟨I₁, J₁, d₁, v₁, B₁, d₁', v₁', B₁', ε₁, hε₁, hB₁, hB₁', h₁⟩ :=
    exists_basis_extension g' hg'
  have h2 (j) : pullRing g (B' j) = B (ε j) := by
    rw [hB', hB, pullRing_cls]
    exact (congrArg (fun s : Σ p, H X p ↦ cls s.1 s.2) (h j)).symm
  have h2' (j) : pullRing g' (B₁' j) = B₁ (ε₁ j) := by
    rw [hB₁', hB₁, pullRing_cls]
    exact (congrArg (fun s : Σ p, H X' p ↦ cls s.1 s.2) (h₁ j)).symm
  refine injective_of_linearIndependent_basis (pullLinear (g.prodMap g')) (crossBasis hY' B' B₁') ?_
  have h3 : pullLinear (g.prodMap g') ∘ crossBasis hY' B' B₁' =
      crossBasis hX' B B₁ ∘ Prod.map ε ε₁ := funext fun ⟨i, j⟩ ↦ by
    rw [Function.comp_apply, Function.comp_apply, Prod.map_apply, crossBasis_apply,
      crossBasis_apply, pullLinear_apply, pullRing_prodMap_crossRing, h2, h2']
  rw [h3]
  exact (crossBasis hX' B B₁).linearIndependent.comp _ (hε.prodMap hε₁)

end Height

namespace WreathSquare

open IsSwapSequence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The classes `T(b)` and `T'(b)` are natural: `(map g)^* T(b) = T((g × g)^* b)`. -/
theorem pullRing_map_transferClass (g : C(X, Y)) (e : Fin 2) (b : HRing (Y × Y)) :
    pullRing (map g) (transferClass Y k e b) =
      transferClass X k e (pullRing (g.prodMap g) b) := by
  change pullRing (map g) (transferRing _ (coverClass Y k e b)) =
    transferRing _ (coverClass X k e _)
  rw [← transferRing_natural isQuotientCoveringMap_mk isQuotientCoveringMap_mk (Cover.map g (.id _))
    (map g) (fun p ↦ (map_mk g p.1 p.2.1 p.2.2).symm) (Cover.map_neg_one_smul g fun _ ↦ rfl),
    coverClass_apply, coverClass_apply, map_mul, ← pullRing_comp, ← pullRing_comp, ← pullRing_comp]
  rfl

/-- The classes `P(a)` are natural, in total cohomology. -/
theorem pullRing_map_powerOp (g : C(X, Y)) {j : ℕ} (a : H Y j) :
    pullRing (map g) (cls (2 * j) (powerOp k a)) = cls (2 * j) (powerOp k (pull g R j a)) := by
  rw [pullRing_cls, pull_map_powerOp]

/-- **Corollary 3.8 of arXiv:2004.12350.** If `g : X → Y` is injective in mod-2 cohomology, then so
is the map `(X × X × S^k)/± → (Y × Y × S^k)/±` induced by `g`, for all `k ≥ 0` and all spaces with
finite dimensional cohomology groups. -/
theorem pull_map_injective (hX : ∀ p, Module.Finite F (H X p)) (g : C(X, Y))
    (hg : ∀ p, Function.Injective (pull g R p)) (k n : ℕ) :
    Function.Injective (pull (map (k := k) g) R n) := by
  have hY (p) : Module.Finite F (H Y p) :=
    have := hX p
    Module.Finite.of_injective (pull g R p).hom (hg p)
  suffices h : Function.Injective (pullRing (map (k := k) g)) from
    (pullRing_injective_iff _).mp h n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨s⟩ := sphere_nonempty 0
    rw [pullRing_injective_iff]
    intro p a b hab
    refine (pullEquiv (homeomorphZero Y s) p).injective ?_
    refine (pullRing_injective_iff _).mp (pullRing_prodMap_injective hX hY g g hg hg) p ?_
    have h := congrArg (pull (fibre X s) R p) hab
    rw [← pull_comp, ← pull_comp, map_comp_fibre, pull_comp, pull_comp] at h
    exact h
  obtain ⟨I, J, d, v, B, d', v', B', ε, hε, hB, hB', h⟩ := exists_basis_extension g hg
  let o : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let o' : LinearOrder J := LinearOrder.lift' ε hε
  have h2 (j) : pullRing g (B' j) = B (ε j) := by
    rw [hB', hB, pullRing_cls]
    exact (congrArg (fun s : Σ p, H X p ↦ cls s.1 s.2) (h j)).symm
  have h3 (j) : pullRing (map g) (cls (2 * d' j) (powerOp k (v' j))) =
      cls (2 * d (ε j)) (powerOp k (v (ε j))) := by
    rw [pullRing_map_powerOp]
    exact (congrArg (fun s : Σ p, H X p ↦ cls (2 * s.1) (powerOp k s.2)) (h j)).symm
  let η : (J × Fin (k + 1)) ⊕ (Pairs J × Fin 2) → (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2) :=
    Sum.map (Prod.map ε id) (Prod.map (fun q ↦ ⟨(ε q.1.1, ε q.1.2), q.2⟩) id)
  have hη : Function.Injective η := by
    refine Sum.map_injective.mpr ⟨hε.prodMap Function.injective_id,
      Function.Injective.prodMap (fun q q' hq ↦ ?_) Function.injective_id⟩
    have h4 := Prod.mk_inj.mp (congrArg Subtype.val hq)
    exact Subtype.ext (Prod.ext (hε h4.1) (hε h4.2))
  refine injective_of_linearIndependent_basis (pullLinear (map g)) (powerBasis hk hY B' hB') ?_
  have h4 : pullLinear (map g) ∘ powerBasis hk hY B' hB' = powerBasis hk hX B hB ∘ η := by
    funext s
    obtain ⟨j, l⟩ | ⟨q, e⟩ := s
    · change pullRing (map g) (powerBasis hk hY B' hB' (.inl (j, l))) =
        powerBasis hk hX B hB (.inl (ε j, l))
      rw [powerBasis_inl, powerBasis_inl, map_mul, map_pow, pullRing_cls _ 1, pull_map_firstClass,
        h3]
    · change pullRing (map g) (powerBasis hk hY B' hB' (.inr (q, e))) =
        powerBasis hk hX B hB (.inr (⟨(ε q.1.1, ε q.1.2), q.2⟩, e))
      rw [powerBasis_inr, powerBasis_inr, pullRing_map_transferClass, pullRing_prodMap_crossRing,
        ← hB', ← hB', ← hB, ← hB, h2, h2]
  rw [h4]
  exact (powerBasis hk hX B hB).linearIndependent.comp _ hη

end WreathSquare

end TopComb
