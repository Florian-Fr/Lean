module

public import TopComb.WreathSquare.Detection
public import TopComb.WreathSquare.TowerQuotient
public import TopComb.WreathSquare.InfiniteEuclidean
public import TopComb.Cohomology.DoubleCover.TransferRing

@[expose] public section

/-!
# The space `(X × X × S^∞)/±`

`InfiniteWreathSquare X` is the orbit space of the involution `(x, y, s) ↦ (y, x, -s)` of
`X × X × S^∞`, for the sphere `S^∞` of `ℝ^∞` (`TopComb.InfiniteSphere`). It contains the spaces
`WreathSquare X k = (X × X × S^k)/±`.

* `Height.DoubleCover.bijective_pull_base`: a map of principal double covers that induces
  isomorphisms of the mod-2 cohomology of the total spaces in degrees `≤ N` induces isomorphisms for
  the bases in degrees `≤ N`.
* `bijective_pull_ofFinite`: if the groups `Hⁱ(X; 𝔽₂)` are finite dimensional, the restriction
  `Hⁿ((X × X × S^∞)/±; 𝔽₂) → Hⁿ((X × X × S^k)/±; 𝔽₂)` is bijective for `n < k`.
* `eq_zero_of_pull_fibre_of_pull_diagonal`: **a class of `(X × X × S^∞)/±` that restricts to zero on
  a fibre `X × X` and on the diagonal `X × ℝP^∞` is zero**, in all degrees.
* `isQuotientCoveringMap_wreath`: if `G` acts on `X` by a covering space action with orbit space
  `Y`, then the wreath product `(G × G) ⋊ ℤ/2` acts on `X × X × S^∞` by a covering space action with
  orbit space `(Y × Y × S^∞)/±`.

These are the spaces for `d = ∞` in Section 3 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück, G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350.
-/

noncomputable section

open Topology MulAction
open TopComb.Postnikov (pull pull_comp pull_id pull_homotopic)

namespace TopComb

open Height

/-! ### Comparison of double covers -/

namespace Height.DoubleCover

variable {E B E' B' : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace B'] [MulAction ℤˣ E] [MulAction ℤˣ E'] {p : C(E, B)} {p' : C(E', B')}

/-- **Comparison of double covers.** Let `f : E → E'` be a map of principal double covers over
`g : B → B'`. If `f` induces isomorphisms in mod-2 cohomology in degrees `≤ N`, then so does `g`.
The proof is by induction with the exact sequence of a double cover. -/
theorem bijective_pull_base (hp : IsQuotientCoveringMap p ℤˣ) (hq : IsQuotientCoveringMap p' ℤˣ)
    (f : C(E, E')) (g : C(B, B')) (h : ∀ e, p' (f e) = g (p e))
    (he : ∀ e, f ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • f e) {N : ℕ}
    (hf : ∀ n ≤ N, Function.Bijective (pull f R n)) :
    ∀ n ≤ N, Function.Bijective (pull g R n) := by
  have hc (n) (x : H B' n) : pull f R n (pull p' R n x) = pull p R n (pull g R n x) := by
    rw [← pull_comp, ← pull_comp, show p'.comp f = g.comp p from ContinuousMap.ext h]
  have ht (n) (z : H E' n) : transfer hp n (pull f R n z) = pull g R n (transfer hq n z) :=
    transfer_natural hp hq f g h he n z
  have hw {n m} (hm : 1 + n = m) (y : H B' n) :
      pull g R m (cup hm (w₁ hq) y) = cup hm (w₁ hp) (pull g R n y) := by
    rw [pull_cup]
    exact congrArg (cup hm · _) (w₁_natural hp hq f g h he)
  have hker {n} (hn : n ≤ N) {x : H B' n} (hx : pull g R n x = 0) : pull p' R n x = 0 := by
    refine (hf n hn).injective ?_
    rw [hc, hx, map_zero, map_zero]
  -- surjectivity follows from injectivity in the same degree and surjectivity in the degree below
  have hsurj {n} (hn : n ≤ N) (hi : ∀ x, pull g R n x = 0 → x = 0)
      (hs : ∀ c, pull p R n c = 0 → ∃ x, pull g R n x = c) :
      Function.Surjective (pull g R n) := fun b ↦ by
    obtain ⟨e, he'⟩ := (hf n hn).surjective (pull p R n b)
    have h1 : transfer hq n e = 0 := hi _ (by
      rw [← ht, he']
      exact transfer_pull hp n b)
    obtain ⟨a, rfl⟩ := exists_pull_eq hq n e h1
    obtain ⟨x, hx⟩ := hs (b - pull g R n a) (by rw [map_sub, ← hc, he', sub_self])
    exact ⟨x + a, by rw [map_add, hx, sub_add_cancel]⟩
  intro n
  induction n with
  | zero =>
    intro hn
    have hi (x) (hx : pull g R 0 x = 0) : x = 0 := pull_injective_zero hq (hker hn hx)
    exact ⟨(injective_iff_map_eq_zero _).mpr hi, hsurj hn hi fun c hc ↦
      ⟨0, by rw [map_zero, pull_injective_zero hp hc]⟩⟩
  | succ n ih =>
    intro hn
    have hb := ih (by omega)
    have hi (x) (hx : pull g R (n + 1) x = 0) : x = 0 := by
      obtain ⟨y, rfl⟩ := exists_w₁_cup_eq hq (add_comm 1 n) (hker hn hx)
      rw [hw] at hx
      obtain ⟨z, hz⟩ := (w₁_cup_eq_zero_iff hp _ _).mp hx
      obtain ⟨z', rfl⟩ := (hf n (by omega)).surjective z
      rw [ht] at hz
      exact (w₁_cup_eq_zero_iff hq _ _).mpr ⟨z', hb.injective hz⟩
    refine ⟨(injective_iff_map_eq_zero _).mpr hi, hsurj hn hi fun c hc ↦ ?_⟩
    obtain ⟨y, rfl⟩ := exists_w₁_cup_eq hp (add_comm 1 n) hc
    obtain ⟨y', rfl⟩ := hb.surjective y
    exact ⟨_, hw _ y'⟩

end Height.DoubleCover

/-! ### The inclusion of the finite dimensional spheres -/

namespace InfiniteSphere

open Examples InfiniteEuclidean

/-- The inclusion `ℝ^{k+1} → ℝ^∞`. -/
def linearInclusion (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] InfiniteEuclidean :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).toLinearMap.smulRight
    (unitVector i)

theorem linearInclusion_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 1))) :
    linearInclusion k v = ∑ i, v i • unitVector i := by
  rw [linearInclusion, LinearMap.sum_apply]
  rfl

theorem continuous_linearInclusion (k : ℕ) : Continuous (linearInclusion k) := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦
      ∑ i, v i • unitVector (i : ℕ) := by fun_prop
  exact h.congr fun v ↦ (linearInclusion_apply v).symm

theorem eucNorm_linearInclusion {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 1))) :
    eucNorm (linearInclusion k v) = ‖v‖ := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have h : toLp (linearInclusion k v) = ∑ i : Fin (k + 1), v i • b i := by
    rw [linearInclusion_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact congrArg (v i • ·) ((Finsupp.linearCombination_single ℝ (1 : ℝ) (i : ℕ)).trans
      (one_smul ℝ _))
  have h1 : Orthonormal ℝ fun i : Fin (k + 1) ↦ b i := b.orthonormal.comp _ Fin.val_injective
  rw [eucNorm, h, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    h1.inner_sum, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ (pow_two _).symm

/-- The inclusion `S^k → S^∞`. -/
def ofSphere (k : ℕ) : C(Sphere k, InfiniteSphere) where
  toFun s := ⟨linearInclusion k s.1, by rw [eucNorm_linearInclusion, norm_eq_of_mem_sphere]⟩
  continuous_toFun := ((continuous_linearInclusion k).comp continuous_subtype_val).subtype_mk _

theorem ofSphere_neg {k : ℕ} (s : Sphere k) : ofSphere k (-s) = -ofSphere k s :=
  val_injective (map_neg (linearInclusion k) s.1)

theorem projection_eq_projection_iff {s t : InfiniteSphere} :
    projection s = projection t ↔ s = t ∨ s = -t := by
  refine isQuotientCoveringMap_projection.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact .inl ((one_smul _ t).symm.trans hu).symm
    · exact .inr ((neg_one_smul t).symm.trans hu).symm
  · rintro (rfl | rfl)
    · exact mem_orbit_self _
    · exact ⟨-1, neg_one_smul t⟩

theorem isOpenQuotientMap_projection : IsOpenQuotientMap projection :=
  isOpenQuotientMap_quotientMk (Γ := ℤˣ) (T := InfiniteSphere)

theorem factorsThrough_ofSphere (k : ℕ) :
    Function.FactorsThrough (projection.comp (ofSphere k)) (Examples.projection k) :=
  fun s t h ↦ projection_eq_projection_iff.mpr <| by
    rcases WreathSquare.projection_eq_projection_iff.mp h with rfl | rfl
    · exact .inl rfl
    · exact .inr (ofSphere_neg t)

/-- The inclusion `ℝP^k → ℝP^∞`. -/
def ofProjective (k : ℕ) : C(RP k, InfiniteProjective) :=
  (WreathSquare.isOpenQuotientMap_projection k).isQuotientMap.lift _ (factorsThrough_ofSphere k)

@[simp] theorem ofProjective_projection {k : ℕ} (s : Sphere k) :
    ofProjective k (Examples.projection k s) = projection (ofSphere k s) :=
  DFunLike.congr_fun ((WreathSquare.isOpenQuotientMap_projection k).isQuotientMap.lift_comp
    _ (factorsThrough_ofSphere k)) s

end InfiniteSphere

/-! ### The space -/

/-- The space `X × X × S^∞` with the action of `ℤ/2` for which `-1` exchanges the first two factors
and acts on the sphere by the antipodal map. -/
def InfiniteWreathSquare.Cover (X : Type) : Type := X × X × InfiniteSphere

namespace InfiniteWreathSquare

open WreathSquare (Wreath swapAut)

variable {X Y Z : Type}

namespace Cover

/-- The involution `(x, y, s) ↦ (y, x, -s)`. -/
def flip (p : Cover X) : Cover X := (p.2.1, p.1, -p.2.2)

theorem flip_involutive : Function.Involutive (flip (X := X)) :=
  fun p ↦ Prod.ext rfl (Prod.ext rfl (neg_neg p.2.2))

instance : MulAction ℤˣ (Cover X) := OrbitCover.signs flip flip_involutive

/-- The element `-1` acts by `(x, y, s) ↦ (y, x, -s)`. -/
theorem neg_one_smul (p : Cover X) : (-1 : ℤˣ) • p = (p.2.1, p.1, -p.2.2) := rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (Cover X) := inferInstanceAs (TopologicalSpace (X × X × InfiniteSphere))

instance [T2Space X] : T2Space (Cover X) := inferInstanceAs (T2Space (X × X × InfiniteSphere))

instance [ContractibleSpace X] : ContractibleSpace (Cover X) :=
  inferInstanceAs (ContractibleSpace (X × X × InfiniteSphere))

theorem continuous_flip : Continuous (flip (X := X)) := by
  change Continuous fun p : X × X × InfiniteSphere ↦ (p.2.1, p.1, -p.2.2)
  fun_prop

/-- The map of total spaces induced by a map `g : X → Y`. -/
def map (g : C(X, Y)) : C(Cover X, Cover Y) :=
  ⟨fun p : X × X × InfiniteSphere ↦ ((g p.1, g p.2.1, p.2.2) : Y × Y × InfiniteSphere),
    by fun_prop⟩

/-- The inclusion `X × X × S^k → X × X × S^∞`. -/
def ofFinite (X : Type) [TopologicalSpace X] (k : ℕ) : C(WreathSquare.Cover X k, Cover X) :=
  ⟨fun p : X × X × Examples.Sphere k ↦
    ((p.1, p.2.1, InfiniteSphere.ofSphere k p.2.2) : X × X × InfiniteSphere), by fun_prop⟩

/-- The inclusion `X × X → X × X × S^∞`, `(x, y) ↦ (x, y, s)`. -/
def slice (X : Type) [TopologicalSpace X] (s : InfiniteSphere) : C(X × X, Cover X) :=
  ⟨fun p ↦ ((p.1, p.2, s) : X × X × InfiniteSphere), by fun_prop⟩

/-- The map `X × S^∞ → X × X × S^∞`, `(x, s) ↦ (x, x, s)`. -/
def diagonal (X : Type) [TopologicalSpace X] : C(X × InfiniteSphere, Cover X) :=
  ⟨fun p ↦ ((p.1, p.1, p.2) : X × X × InfiniteSphere), by fun_prop⟩

/-- The projection `X × X × S^∞ → X × X`. -/
def toProd (X : Type) [TopologicalSpace X] : C(Cover X, X × X) := ⟨fun p ↦ (p.1, p.2.1), by
  change Continuous fun p : X × X × InfiniteSphere ↦ (p.1, p.2.1)
  fun_prop⟩

/-- The inclusion of a slice is a homotopy equivalence, since `S^∞` is contractible. -/
theorem bijective_pull_slice (s : InfiniteSphere) (n : ℕ) :
    Function.Bijective (pull (slice X s) R n) := by
  obtain ⟨t, ⟨K⟩⟩ := id_nullhomotopic InfiniteSphere
  obtain ⟨γ⟩ := PathConnectedSpace.joined t s
  have h1 : (ContinuousMap.id (Cover X)).Homotopic ((slice X t).comp (toProd X)) :=
    ⟨⟨⟨fun p : unitInterval × X × X × InfiniteSphere ↦
      ((p.2.1, p.2.2.1, K (p.1, p.2.2.2)) : X × X × InfiniteSphere), by fun_prop⟩,
      fun p ↦ Prod.ext rfl (Prod.ext rfl (K.apply_zero p.2.2)),
      fun p ↦ Prod.ext rfl (Prod.ext rfl (K.apply_one p.2.2))⟩⟩
  have h2 : ((slice X t).comp (toProd X)).Homotopic ((slice X s).comp (toProd X)) :=
    ⟨⟨⟨fun p : unitInterval × X × X × InfiniteSphere ↦
      ((p.2.1, p.2.2.1, γ p.1) : X × X × InfiniteSphere), by fun_prop⟩,
      fun p ↦ Prod.ext rfl (Prod.ext rfl γ.source),
      fun p ↦ Prod.ext rfl (Prod.ext rfl γ.target)⟩⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨pull (toProd X) R n, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← pull_comp, ← pull_homotopic (h1.trans h2), pull_id]
  · rw [← pull_comp]
    exact pull_id x

end Cover

end InfiniteWreathSquare

/-- **The space `(X × X × S^∞)/±`**, where `-1` exchanges the two factors `X` and acts on the sphere
by the antipodal map. -/
def InfiniteWreathSquare (X : Type) : Type := orbitRel.Quotient ℤˣ (InfiniteWreathSquare.Cover X)

namespace InfiniteWreathSquare

open WreathSquare (Wreath swapAut)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n k : ℕ}

instance : TopologicalSpace (InfiniteWreathSquare X) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient ℤˣ (Cover X)))

/-! ### The action of the wreath product -/

section Wreath

variable {G : Type} [Group G] [MulAction G X]

/-- The action of `G × G` on the first two factors of `X × X × S^∞`. -/
def pairAct (h : G × G) (p : Cover X) : Cover X := (h.1 • p.1, h.2 • p.2.1, p.2.2)

omit [TopologicalSpace X] in
theorem smul_pairAct (u : ℤˣ) (h : G × G) (p : Cover X) :
    u • pairAct h p = pairAct (swapAut G u h) (u • p) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul, map_one]
    rfl
  · rfl

omit [TopologicalSpace X] in
theorem pairAct_mul (h h' : G × G) (p : Cover X) :
    pairAct (h * h') p = pairAct h (pairAct h' p) :=
  Prod.ext (mul_smul _ _ _) (Prod.ext (mul_smul _ _ _) rfl)

/-- **The action of the wreath product** `(G × G) ⋊ ℤ/2` on `X × X × S^∞`: the pair `(h₁, h₂)` acts
on the first two factors, and the generator of `ℤ/2` acts by `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. -/
instance wreathAction : MulAction (Wreath G) (Cover X) where
  smul g p := pairAct g.left (g.right • p)
  one_smul p := by
    change pairAct (1 : G × G) ((1 : ℤˣ) • p) = p
    rw [one_smul]
    exact Prod.ext (one_smul _ _) (Prod.ext (one_smul _ _) rfl)
  mul_smul g g' p := by
    change pairAct (g.left * swapAut G g.right g'.left) ((g.right * g'.right) • p) =
      pairAct g.left (g.right • pairAct g'.left (g'.right • p))
    rw [pairAct_mul, smul_pairAct, mul_smul]

omit [TopologicalSpace X] in
theorem wreath_smul_def (g : Wreath G) (p : Cover X) : g • p = pairAct g.left (g.right • p) := rfl

omit [TopologicalSpace X] in
theorem toSphere_wreath_smul (g : Wreath G) (p : Cover X) : (g • p).2.2 = g.right • p.2.2 := by
  obtain ⟨h, u⟩ := g
  rcases Int.units_eq_one_or u with rfl | rfl
  · change ((1 : ℤˣ) • p).2.2 = (1 : ℤˣ) • p.2.2
    rw [one_smul, one_smul]
  · exact (InfiniteSphere.neg_one_smul p.2.2).symm

end Wreath

/-! ### The double cover -/

/-- The projection `(x, y, s) ↦ [x, y, s]` of the double cover. -/
def mk : C(Cover X, InfiniteWreathSquare X) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

instance : ContinuousConstSMul ℤˣ (Cover X) := ⟨fun g ↦ by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact continuous_id
  · exact Cover.continuous_flip (X := X)⟩

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (X := X)) := isOpenQuotientMap_quotientMk

theorem mk_eq_mk_iff_smul {p q : Cover X} : mk p = mk q ↔ p = q ∨ p = (-1 : ℤˣ) • q := by
  have h : mk p = mk q ↔ ∃ g : ℤˣ, g • q = p := Quotient.eq (r := orbitRel ℤˣ (Cover X))
  rw [h]
  constructor
  · rintro ⟨g, hg⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl ((one_smul _ q).symm.trans hg).symm
    · exact Or.inr hg.symm
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, rfl⟩

/-- The projection `X × X × S^∞ → (X × X × S^∞)/±` is a principal double cover. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap (mk (X := X)) ℤˣ where
  toIsQuotientMap := isOpenQuotientMap_mk.isQuotientMap
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq (r := orbitRel ℤˣ (Cover X))
  disjoint p := by
    obtain ⟨U, hU, h⟩ := InfiniteSphere.isQuotientCoveringMap_projection.disjoint p.2.2
    have hs : Continuous fun p : X × X × InfiniteSphere ↦ p.2.2 := by fun_prop
    refine ⟨(fun p : X × X × InfiniteSphere ↦ p.2.2) ⁻¹' U, hs.continuousAt hU, fun g hg ↦ h g ?_⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := hg
    refine ⟨g • q.2.2, ⟨q.2.2, hq, rfl⟩, ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul]
      exact hq
    · rw [InfiniteSphere.neg_one_smul]
      exact hq'

/-- The inclusion `(x, y) ↦ [x, y, s]` of the fibre over the point `[s]` of `ℝP^∞`. -/
def fibre (X : Type) [TopologicalSpace X] (s : InfiniteSphere) : C(X × X, InfiniteWreathSquare X) :=
  mk.comp (Cover.slice X s)

theorem isOpenQuotientMap_prod_projection (X : Type) [TopologicalSpace X] :
    IsOpenQuotientMap ((ContinuousMap.id X).prodMap InfiniteSphere.projection) :=
  IsOpenQuotientMap.id.prodMap InfiniteSphere.isOpenQuotientMap_projection

theorem factorsThrough_diagonal (X : Type) [TopologicalSpace X] :
    Function.FactorsThrough (mk.comp (Cover.diagonal X))
      ((ContinuousMap.id X).prodMap InfiniteSphere.projection) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk_inj.mp h
  obtain rfl : x = y := h1
  refine mk_eq_mk_iff_smul.mpr ?_
  rcases InfiniteSphere.projection_eq_projection_iff.mp h2 with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **The diagonal** `X × ℝP^∞ → (X × X × S^∞)/±`, `(x, [s]) ↦ [x, x, s]`. -/
def diagonal (X : Type) [TopologicalSpace X] : C(X × InfiniteProjective, InfiniteWreathSquare X) :=
  (isOpenQuotientMap_prod_projection X).isQuotientMap.lift _ (factorsThrough_diagonal X)

@[simp] theorem diagonal_projection (x : X) (s : InfiniteSphere) :
    diagonal X (x, InfiniteSphere.projection s) = mk (x, x, s) :=
  DFunLike.congr_fun ((isOpenQuotientMap_prod_projection X).isQuotientMap.lift_comp
    _ (factorsThrough_diagonal X)) (x, s)

/-! ### Comparison with the spheres of finite dimension -/

/-- The inclusion `(X × X × S^k)/± → (X × X × S^∞)/±`. -/
def ofFinite (X : Type) [TopologicalSpace X] (k : ℕ) :
    C(WreathSquare X k, InfiniteWreathSquare X) :=
  WreathSquare.lift (mk.comp (Cover.ofFinite X k)) fun x y s ↦
    mk_eq_mk_iff_smul.mpr (.inr (congrArg (fun t ↦ ((y, x, t) : X × X × InfiniteSphere))
      (InfiniteSphere.ofSphere_neg s)))

@[simp] theorem ofFinite_mk (x y : X) (s : Examples.Sphere k) :
    ofFinite X k (WreathSquare.mk (x, y, s)) = mk (x, y, InfiniteSphere.ofSphere k s) :=
  WreathSquare.lift_mk _ _ x y s

/-- In degrees `n < k` the inclusion `X × X × S^k → X × X × S^∞` is an isomorphism in
cohomology. -/
theorem Cover.bijective_pull_ofFinite (hX : ∀ p, Module.Finite F (H X p)) (hn : n < k) :
    Function.Bijective (pull (Cover.ofFinite X k) R n) := by
  obtain ⟨s⟩ := TopComb.sphere_nonempty k
  have h1 : Function.Bijective (pull (WreathSquare.Cover.slice X s) R n) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨pull WreathSquare.Cover.toProd R n,
      WreathSquare.Cover.pull_toProd_pull_slice hX hn s, fun x ↦ ?_⟩
    rw [← pull_comp]
    exact pull_id x
  have h2 := Cover.bijective_pull_slice (X := X) (InfiniteSphere.ofSphere k s) n
  have h3 : ⇑(pull (Cover.slice X (InfiniteSphere.ofSphere k s)) R n) =
      ⇑(pull (WreathSquare.Cover.slice X s) R n) ∘ ⇑(pull (Cover.ofFinite X k) R n) :=
    funext fun x ↦ pull_comp (WreathSquare.Cover.slice X s) (Cover.ofFinite X k) R n x
  rw [h3] at h2
  exact h1.of_comp_iff' _ |>.mp h2

/-- **Comparison with `S^k`.** If the groups `Hⁱ(X; 𝔽₂)` are finite dimensional, the restriction
`Hⁿ((X × X × S^∞)/±; 𝔽₂) → Hⁿ((X × X × S^k)/±; 𝔽₂)` is bijective for `n < k`. -/
theorem bijective_pull_ofFinite (hX : ∀ p, Module.Finite F (H X p)) (hn : n < k) :
    Function.Bijective (pull (ofFinite X k) R n) :=
  DoubleCover.bijective_pull_base (N := n) WreathSquare.isQuotientCoveringMap_mk
    isQuotientCoveringMap_mk (Cover.ofFinite X k) (ofFinite X k)
    (fun p ↦ (ofFinite_mk p.1 p.2.1 p.2.2).symm)
    (fun p ↦ congrArg (fun t ↦ ((p.2.1, p.1, t) : X × X × InfiniteSphere))
      (InfiniteSphere.ofSphere_neg p.2.2))
    (fun _ hm ↦ Cover.bijective_pull_ofFinite hX (hm.trans_lt hn)) n le_rfl

/-- The maps `X × X → (X × X × S^∞)/±` onto two fibres are homotopic. -/
theorem fibre_homotopic (s t : InfiniteSphere) : (fibre X s).Homotopic (fibre X t) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined s t
  refine ⟨⟨mk.comp ⟨fun p : unitInterval × X × X ↦
    ((p.2.1, p.2.2, γ p.1) : X × X × InfiniteSphere), by fun_prop⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · exact congrArg (fun t ↦ mk (p.1, p.2, t)) γ.source
  · exact congrArg (fun t ↦ mk (p.1, p.2, t)) γ.target

theorem ofFinite_comp_fibre (s : Examples.Sphere k) :
    (ofFinite X k).comp (WreathSquare.fibre X s) = fibre X (InfiniteSphere.ofSphere k s) :=
  ContinuousMap.ext fun p ↦ ofFinite_mk p.1 p.2 s

theorem ofFinite_comp_diagonal : (ofFinite X k).comp (WreathSquare.diagonal X k) =
    (diagonal X).comp ((ContinuousMap.id X).prodMap (InfiniteSphere.ofProjective k)) :=
  WreathSquare.prod_projective_hom_ext fun x s ↦ by
    change ofFinite X k (WreathSquare.diagonal X k (x, Examples.projection k s)) =
      diagonal X (x, InfiniteSphere.ofProjective k (Examples.projection k s))
    rw [WreathSquare.diagonal_projection, ofFinite_mk, InfiniteSphere.ofProjective_projection,
      diagonal_projection]

/-- **Detection on a fibre and on the diagonal.** Let the groups `Hⁱ(X; 𝔽₂)` be finite dimensional.
A class of `(X × X × S^∞)/±` that restricts to zero on a fibre `X × X` and on the diagonal
`X × ℝP^∞` is zero. -/
theorem eq_zero_of_pull_fibre_of_pull_diagonal (hX : ∀ p, Module.Finite F (H X p))
    (s : InfiniteSphere) {x : H (InfiniteWreathSquare X) n} (hfibre : pull (fibre X s) R n x = 0)
    (hdiagonal : pull (diagonal X) R n x = 0) : x = 0 := by
  obtain ⟨t⟩ := TopComb.sphere_nonempty (n + 1)
  refine (bijective_pull_ofFinite hX (Nat.lt_succ_self n)).injective ?_
  rw [map_zero]
  refine WreathSquare.eq_zero_of_pull_fibre_of_pull_diagonal hX (Nat.lt_succ_self n) t ?_ ?_
  · rw [← pull_comp, ofFinite_comp_fibre, pull_homotopic (fibre_homotopic _ s), hfibre]
  · rw [← pull_comp, ofFinite_comp_diagonal, pull_comp, hdiagonal, map_zero]

/-! ### Covering space actions of wreath products -/

section Covering

variable {G : Type} [Group G] [MulAction G X] {q : C(X, Y)}

/-- **The wreath product acts by a covering space action.** If `q : X → Y` is the quotient covering
map of an action of `G`, then `X × X × S^∞ → (Y × Y × S^∞)/±` is the quotient covering map of the
action of `(G × G) ⋊ ℤ/2`. -/
theorem isQuotientCoveringMap_wreath (hq : IsQuotientCoveringMap q G) :
    IsQuotientCoveringMap (mk.comp (Cover.map q)) (Wreath G) where
  toIsQuotientMap := by
    have hq' : IsOpenQuotientMap q :=
      ⟨hq.surjective, q.continuous, hq.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
    have h : IsOpenQuotientMap (Cover.map q) := hq'.prodMap (hq'.prodMap .id)
    exact (isOpenQuotientMap_mk.comp h).isQuotientMap
  continuous_const_smul g := by
    have := hq.toContinuousConstSMul
    have h : Continuous fun p : X × X × InfiniteSphere ↦
        ((g.left.1 • p.1, g.left.2 • p.2.1, p.2.2) : X × X × InfiniteSphere) := by fun_prop
    exact h.comp (continuous_const_smul (T := Cover X) g.right)
  apply_eq_iff_mem_orbit {p p'} := by
    have h0 (x x' : X) : q x = q x' ↔ ∃ g : G, g • x' = x := hq.apply_eq_iff_mem_orbit
    have h1 (p p' : Cover X) : Cover.map q p = Cover.map q p' ↔
        ∃ h : G × G, pairAct h p' = p := by
      constructor
      · intro h
        obtain ⟨g, hg⟩ := (h0 _ _).1 (congrArg (fun z : Y × Y × InfiniteSphere ↦ z.1) h)
        obtain ⟨g', hg'⟩ := (h0 _ _).1 (congrArg (fun z : Y × Y × InfiniteSphere ↦ z.2.1) h)
        have h3 : p.2.2 = p'.2.2 := congrArg (fun z : Y × Y × InfiniteSphere ↦ z.2.2) h
        exact ⟨(g, g'), Prod.ext hg (Prod.ext hg' h3.symm)⟩
      · rintro ⟨h, rfl⟩
        exact Prod.ext ((h0 _ _).2 ⟨h.1, rfl⟩) (Prod.ext ((h0 _ _).2 ⟨h.2, rfl⟩) rfl)
    change mk (Cover.map q p) = mk (Cover.map q p') ↔ ∃ g : Wreath G, g • p' = p
    rw [mk_eq_mk_iff_smul, show (-1 : ℤˣ) • Cover.map q p' = Cover.map q ((-1 : ℤˣ) • p') from rfl,
      h1, h1]
    constructor
    · rintro (⟨h, hh⟩ | ⟨h, hh⟩)
      · exact ⟨⟨h, 1⟩, by rw [wreath_smul_def, one_smul, hh]⟩
      · exact ⟨⟨h, -1⟩, hh⟩
    · rintro ⟨⟨h, u⟩, hh⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact .inl ⟨h, by rwa [wreath_smul_def, one_smul] at hh⟩
      · exact .inr ⟨h, hh⟩
  disjoint p := by
    obtain ⟨U₁, hU₁, h₁⟩ := hq.disjoint p.1
    obtain ⟨U₂, hU₂, h₂⟩ := hq.disjoint p.2.1
    obtain ⟨V, hV, h⟩ := InfiniteSphere.isQuotientCoveringMap_projection.disjoint p.2.2
    refine ⟨(U₁ ×ˢ U₂ ×ˢ V : Set (X × X × InfiniteSphere)),
      prod_mem_nhds hU₁ (prod_mem_nhds hU₂ hV), ?_⟩
    rintro ⟨g, u⟩ ⟨_, ⟨p', hp', rfl⟩, hg⟩
    have h2 : u • p'.2.2 ∈ V := toSphere_wreath_smul (⟨g, u⟩ : Wreath G) p' ▸ hg.2.2
    obtain rfl : u = 1 := h u ⟨_, ⟨p'.2.2, hp'.2.2, rfl⟩, h2⟩
    have h3 : (⟨g, 1⟩ : Wreath G) • p' = pairAct g p' := congrArg (pairAct g) (one_smul _ p')
    have hg' : pairAct g p' ∈ (U₁ ×ˢ U₂ ×ˢ V : Set (X × X × InfiniteSphere)) := h3 ▸ hg
    have h4 : g.1 = 1 := h₁ _ ⟨_, ⟨p'.1, hp'.1, rfl⟩, hg'.1⟩
    have h5 : g.2 = 1 := h₂ _ ⟨_, ⟨p'.2.1, hp'.2.1, rfl⟩, hg'.2.1⟩
    exact SemidirectProduct.ext (Prod.ext h4 h5) rfl

end Covering

end InfiniteWreathSquare

end TopComb
