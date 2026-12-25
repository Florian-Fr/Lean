module

public import TopComb.WreathSquareSpectral.SquareClasses
public import TopComb.WreathSquareSpectral.TwistedPages
public import TopComb.Cohomology.DoubleCover.TransferSequence
public import TopComb.Index.OrbitCover

/-!
# Bundles with fibre the square of a space

Let `p : E → B` be a principal double cover with path connected `E`, let `X` be a space and let
`π : W → B` be the associated bundle with fibre `X × X`, where `-1` exchanges the two factors. The
coefficients are `𝔽₂`.

* Every class of `X × X` that is invariant under the exchange `τ` is the restriction of a class of
  `W` (`TopComb.WreathSquareSpectral.exists_restriction_eq`): `a × a` is the restriction of the
  norm of the double cover `E × X × X → W`, and `m + τ^* m` is the restriction of the transfer.
* `E₂^{n,s}` of the Serre spectral sequence of `π`, for `1 ≤ n` and `Hⁱ(E) = 0` for `1 ≤ i ≤ n`, is
  isomorphic to `H^{s/2}(X)` for even `s` and zero for odd `s`
  (`TopComb.WreathSquareSpectral.exists_evenColumnEquiv`,
  `TopComb.WreathSquareSpectral.subsingleton_oddColumn`).

There is no hypothesis on `X`.

## References

* P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
  configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet TauCeti Module Topology

namespace TopComb.WreathSquareSpectral

open Height (H Sing cross)
open Height.DoubleCover (deck norm transfer)
open Postnikov (pull pull_comp)

local notation "𝔽" => ZMod 2

/-- The space `X × X` with the operation of `ℤ/2` for which `-1` exchanges the two factors. -/
def Square (X : Type) : Type := X × X

namespace Square

variable {X : Type}

instance [TopologicalSpace X] : TopologicalSpace (Square X) :=
  inferInstanceAs (TopologicalSpace (X × X))

instance : MulAction ℤˣ (Square X) := OrbitCover.signs (E := X × X) Prod.swap Prod.swap_swap

theorem neg_one_smul (z : Square X) : (-1 : ℤˣ) • z = Prod.swap (α := X) (β := X) z := rfl

instance [TopologicalSpace X] : ContinuousConstSMul ℤˣ (Square X) := ⟨fun g ↦ by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact continuous_id.congr fun z ↦ (one_smul ℤˣ z).symm
  · exact continuous_swap (X := X) (Y := X)⟩

end Square

variable {X : Type} [TopologicalSpace X]

/-- The operation of `-1` on `H^s(X × X; 𝔽₂)` is the exchange of the two factors. -/
theorem fibreInvolution_square (s : ℕ) (u : FibreCohomology (Square X) s) :
    fibreInvolution (Square X) s u = swapPull X s u := fibreInvolution_apply s u

theorem mem_fixedPart_square {s : ℕ} {u : FibreCohomology (Square X) s} :
    u ∈ fixedPart (fibreInvolution (Square X) s) ↔ swapPull X s u = u :=
  mem_fixedPart.trans ⟨fun h ↦ (fibreInvolution_square s u).symm.trans h,
    fun h ↦ (fibreInvolution_square s u).trans h⟩

variable {E B W : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace W]
  [MulAction ℤˣ E] {p : C(E, B)} {q : C(E × Square X, W)} {π : C(W, B)}

/-! ### Restriction to the fibre -/

/-- The inclusion of a fibre into `E × X × X`. -/
def slice (X : Type) [TopologicalSpace X] (e : E) : C(X × X, E × Square X) :=
  ⟨fun y ↦ (e, y), by exact Continuous.prodMk continuous_const continuous_id⟩

/-- The projection `E × X × X → X × X`. -/
def toSquare (E X : Type) [TopologicalSpace E] [TopologicalSpace X] : C(E × Square X, X × X) :=
  ⟨Prod.snd, continuous_snd⟩

/-- The restriction to the fibre over `p e`. -/
abbrev restrict (q : C(E × Square X, W)) (e : E) (s : ℕ) (w : H W s) : H (X × X) s :=
  pull (IsAssociatedBundle.fibreMap q e) Height.R s w

omit [MulAction ℤˣ E] in
theorem restrict_eq (e : E) (s : ℕ) (w : H W s) :
    restrict q e s w = pull (slice X e) Height.R s (pull q Height.R s w) :=
  pull_comp (slice X e) q Height.R s w

/-- The restriction of the transfer of the pullback of `m` is `m + τ^* m`. -/
theorem restrict_transfer (hq : IsQuotientCoveringMap q ℤˣ) (e : E) (s : ℕ) (m : H (X × X) s) :
    restrict q e s (transfer hq s
      (pull (toSquare E X) Height.R s m)) = m + swapPull X s m := by
  rw [restrict_eq, Height.DoubleCover.pull_transfer, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (pull_comp (slice X e) (toSquare E X) Height.R s m).symm.trans
      (Postnikov.pull_id m)
  · refine (congrArg _ (pull_comp (deck hq (-1)) (toSquare E X) Height.R s m).symm).trans ?_
    exact (pull_comp (slice X e) _ Height.R s m).symm

/-- The restriction of the norm of the pullback of `a` is `a × a`. -/
theorem restrict_norm (hq : IsQuotientCoveringMap q ℤˣ) (e : E) (j : ℕ) (a : H X j) :
    restrict q e (2 * j) (norm hq j (pull ((ContinuousMap.fst : C(X × X, X)).comp
      (toSquare E X)) Height.R j a)) =
        cross (two_mul j).symm a a := by
  rw [restrict_eq, Height.DoubleCover.pull_norm, Height.pull_cup, cross]
  refine congrArg₂ (fun x y ↦ Height.cup _ x y) (pull_comp _ _ _ _ _).symm ?_
  refine (congrArg _ (pull_comp _ _ _ _ _).symm).trans ?_
  exact (pull_comp _ _ _ _ _).symm

/-- **Every invariant class of `X × X` is the restriction of a class of the total space.** -/
theorem exists_restriction_eq (hq : IsQuotientCoveringMap q ℤˣ) (e : E) (s : ℕ) (u : H (X × X) s)
    (hu : swapPull X s u = u) : ∃ w, restrict q e s w = u := by
  rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
  · obtain ⟨a, m, rfl⟩ := exists_cross_self_add_norm (two_mul j).symm hu
    have h₁ (w w' : H W (2 * j)) :
        restrict q e _ (w + w') = restrict q e _ w + restrict q e _ w' := map_add _ _ _
    exact ⟨_, (h₁ _ _).trans
      (congrArg₂ (· + ·) (restrict_norm hq e j a) (restrict_transfer hq e _ m))⟩
  · obtain ⟨m, rfl⟩ := exists_norm_of_odd (odd_two_mul_add_one j) hu
    exact ⟨_, restrict_transfer hq e _ m⟩

/-! ### The columns of the second page -/

/-- The diagonal part as a linear map on the invariant classes of degree `2j`. -/
def diagonalMap (X : Type) [TopologicalSpace X] (j : ℕ) :
    fixedPart (fibreInvolution (Square X) (2 * j)) →ₗ[𝔽] H X j where
  toFun u := diagonalPart (two_mul j).symm u.1 (mem_fixedPart_square.1 u.2)
  map_add' u v := diagonalPart_add _ u.1 v.1 _ _ _
  map_smul' r u := diagonalPart_smul _ r u.1 _ _

theorem surjective_diagonalMap (j : ℕ) : Function.Surjective (diagonalMap X j) := fun a ↦
  ⟨⟨cross (two_mul j).symm a a, mem_fixedPart_square.2 (swapPull_cross_self _ a)⟩,
    diagonalPart_cross_self _ a⟩

theorem diagonalMap_eq_zero_iff (j : ℕ) (u : fixedPart (fibreInvolution (Square X) (2 * j))) :
    diagonalMap X j u = 0 ↔ ∃ m, u.1 = m + fibreInvolution (Square X) (2 * j) m :=
  (diagonalPart_eq_zero_iff (two_mul j).symm u.1 (mem_fixedPart_square.1 u.2)).trans <|
    exists_congr fun (m : FibreCohomology (Square X) (2 * j)) ↦
      Iff.of_eq (congrArg (fun z : FibreCohomology (Square X) (2 * j) ↦ u.1 = m + z)
        (fibreInvolution_square (2 * j) m).symm)

variable [PathConnectedSpace E] (h : IsAssociatedBundle ℤˣ p q π)

open IsAssociatedBundle

/-- **The columns `n ≥ 1`, even rows**: `E₂^{n,2j} ≅ Hʲ(X; 𝔽₂)`, such that `wⁿ · (a × a)`
corresponds to `a` and `wⁿ · (m + τ^* m) = 0`. -/
theorem exists_evenColumnEquiv {n : ℕ} (hn : n ≠ 0) (hE : ∀ i < n, Subsingleton (H E (i + 1)))
    (j : ℕ) : ∃ ε : SecondPage π n (2 * j) ≃ₗ[𝔽] H X j,
      ∀ u, ε (h.powerClass n (2 * j) u) = diagonalMap X j u :=
  h.exists_columnEquiv hn hE (diagonalMap X j) (surjective_diagonalMap j)
    (diagonalMap_eq_zero_iff j)

include h in
/-- **The columns `n ≥ 1`, odd rows** are zero. -/
theorem subsingleton_oddColumn {n : ℕ} (hn : n ≠ 0) (hE : ∀ i < n, Subsingleton (H E (i + 1)))
    {s : ℕ} (hs : Odd s) : Subsingleton (SecondPage π n s) := by
  have key (x : SecondPage π n s) : x = 0 := by
    obtain ⟨u, rfl⟩ := h.surjective_powerClass hE x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine (h.powerClass_succ_eq_zero_iff (fun i hi ↦ hE i (by omega)) u).2 ?_
    simp_rw [fibreInvolution_square]
    exact exists_norm_of_odd hs (mem_fixedPart_square.1 u.2)
  exact ⟨fun x y ↦ (key x).trans (key y).symm⟩

include h in
/-- **Collapse** for a double cover by a space with the cohomology of a point. -/
theorem degenerates_square_of_acyclic (hE : ∀ i, Subsingleton (H E (i + 1))) :
    (serreTower 𝔽 π).Degenerates :=
  h.degenerates_of_acyclic (Classical.choice PathConnectedSpace.nonempty) hE fun s u hu ↦
    exists_restriction_eq h.total _ s u ((fibreInvolution_square s u).symm.trans hu)

include h in
/-- **Collapse** for a double cover by a space with the cohomology of a sphere. -/
theorem degenerates_square_of_sphere {N : ℕ} (hE : IsSphereCover E B N) :
    (serreTower 𝔽 π).Degenerates :=
  h.degenerates_of_sphere (Classical.choice PathConnectedSpace.nonempty) hE fun s u hu ↦
    exists_restriction_eq h.total _ s u ((fibreInvolution_square s u).symm.trans hu)

end TopComb.WreathSquareSpectral
