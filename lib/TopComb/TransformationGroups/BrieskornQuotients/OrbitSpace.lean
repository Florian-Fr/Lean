module

public import TopComb.TransformationGroups.BrieskornQuotients.InvariantTube
public import TopComb.TransformationGroups.BrieskornQuotients.TubeComplement
public import TopComb.TransformationGroups.BrieskornQuotients.VarietyGroups

/-!
# The orbit space `X = (W - U)/S¹` and the fixed set `F` of `ℤ_p`

Let `U` be an invariant open tube of the fixed circle `K` of `W = W_{p,q}^{4n+1}`, disjoint from
`W_q^{4n-1} = {u = 0}` (Bredon, *Introduction to Compact Transformation Groups*, p. 392). The circle
acts freely on `W - U`, the group `ℤ_p` acts on `X = (W - U)/S¹`, and its fixed set `F` is the
image of `W_q^{4n-1}/S¹`.

* `TopComb.RotVariety.fixedPoints_roots`: the fixed set of `ℤ_p` on `W` is `W_q^{4n-1}`;
* `TopComb.RotVariety.IsInvariantTube`: the invariant tubes, `exists_isInvariantTube`;
* `TopComb.RotVariety.OrbitSpace`: the space `X` with the action of `ℤ_p`;
* `TopComb.RotVariety.fixedHomeomorph`: the homeomorphism `W_q^{4n-1}/S¹ ≈ F`;
* `TopComb.RotVariety.isIntCohomologySphere_compl`: `W - U` is a cohomology `(4n - 1)`-sphere.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology TopComb.Cech

namespace TopComb.RotVariety

variable {p q n : ℕ}

instance [h : NeZero p] : NeZero (![p, q] 0) := h

/-- The points with `u = 0` are fixed under `ℤ_p`. -/
theorem roots_smul_eq_self [NeZero p] {w : RotVariety ![p, q] n} (h : w.base 0 = 0)
    (ζ : Roots ![p, q] n 0) : ζ • w = w := by
  refine ext (fun j => ?_) fun k => fib_roots_smul 0 ζ w k
  rw [base_roots_smul]
  split_ifs with hj
  · rw [hj, h, mul_zero]
  · rfl

/-- For `p > 1` there is a root of unity `ζ` that changes `u` whenever `u ≠ 0`. -/
theorem exists_root_forall [NeZero p] (hp : 1 < p) : ∃ ζ : Roots ![p, q] n 0,
    ∀ w : RotVariety ![p, q] n, (ζ • w).base 0 = w.base 0 → w.base 0 = 0 := by
  have hcard : 1 < Fintype.card (Roots ![p, q] n 0) := by
    rw [Brieskorn.card_coordRoots]
    exact hp
  obtain ⟨ζ, hζ⟩ := Fintype.exists_ne_of_one_lt_card hcard 1
  refine ⟨ζ, fun w h => ?_⟩
  rw [base_roots_smul, ite_eq_left rfl] at h
  by_contra h0
  exact hζ (Subtype.ext (Units.ext (mul_right_cancel₀ h0 (h.trans (one_mul _).symm))))

/-- **The fixed set of `ℤ_p` on `W_{p,q}^{4n+1}`**, `p > 1`, is `W_q^{4n-1} = {u = 0}` (Bredon,
*Introduction to Compact Transformation Groups*, p. 392). -/
theorem fixedPoints_roots [NeZero p] (hp : 1 < p) :
    fixedPoints (Roots ![p, q] n 0) (RotVariety ![p, q] n) = range (incl (NeZero.ne p)) := by
  refine Subset.antisymm (fun w h => ?_) (range_subset_iff.2 fun v => roots_smul_eq_self rfl)
  obtain ⟨ζ, hζ⟩ := exists_root_forall (q := q) (n := n) hp
  exact exists_incl_eq (NeZero.ne p) (hζ w (congrArg (fun w => w.base 0) (h ζ)))

/-- **The invariant tubes** of the fixed circle `K = {z = 0}` of `W_{p,q}^{4n+1}` that are disjoint
from `W_q^{4n-1} = {u = 0}` (Bredon, *Introduction to Compact Transformation Groups*, p. 392): open
sets `U ⊇ K`, invariant under `S¹` and `ℤ_p`, with a homeomorphism `U ≈ S¹ × ℝ⁴ⁿ` that takes `K` to
`S¹ × 0`. -/
structure IsInvariantTube [NeZero p] (U : Set (RotVariety ![p, q] n)) : Prop where
  isOpen : IsOpen U
  smul_mem : ∀ (c : Circle), ∀ w ∈ U, c • w ∈ U
  roots_smul_mem : ∀ (ζ : Roots ![p, q] n 0), ∀ w ∈ U, ζ • w ∈ U
  fixed_mem : ∀ w : RotVariety ![p, q] n, (∀ k, w.fib k = 0) → w ∈ U
  base_ne_zero : ∀ w ∈ U, w.base 0 ≠ 0
  exists_homeomorph : ∃ e : U ≃ₜ Circle × EuclideanSpace ℝ (Fin (4 * n)),
    ∀ w, (e w).2 = 0 ↔ ∀ k, w.1.fib k = 0

/-- **Invariant tubes exist** (Bredon, *Introduction to Compact Transformation Groups*, p. 392):
for example `{|z|² < |v|^q}`. -/
theorem exists_isInvariantTube [NeZero p] (hq : q ≠ 0) (hpq : p.Coprime q) :
    ∃ U : Set (RotVariety ![p, q] n), IsInvariantTube U :=
  ⟨tube p q n, isOpen_tube, fun c _ => smul_mem_tube c, fun ζ _ => roots_smul_mem_tube ζ,
    fun _ => mem_tube_of_fib_eq_zero (NeZero.ne p) hq,
    fun _ => base_zero_ne_zero (NeZero.ne p) hq, exists_tubeHomeomorph (NeZero.ne p) hq hpq⟩

variable [NeZero p] {U : Set (RotVariety ![p, q] n)} (hU : IsInvariantTube U)

/-- The complement `W - U` of an invariant tube. -/
def Compl (_ : IsInvariantTube U) : Type := (Uᶜ : Set (RotVariety ![p, q] n))

namespace Compl

/-- The point of `W` that a point of `W - U` is. -/
def val {hU : IsInvariantTube U} (w : Compl hU) : RotVariety ![p, q] n := Subtype.val w

theorem val_notMem {hU : IsInvariantTube U} (w : Compl hU) : w.val ∉ U := w.2

instance : TopologicalSpace (Compl hU) :=
  inferInstanceAs (TopologicalSpace (Uᶜ : Set (RotVariety ![p, q] n)))

instance : T2Space (Compl hU) := inferInstanceAs (T2Space (Uᶜ : Set (RotVariety ![p, q] n)))

instance : CompactSpace (Compl hU) :=
  isCompact_iff_compactSpace.1 hU.isOpen.isClosed_compl.isCompact

instance : MulAction Circle (Compl hU) where
  smul c w := ⟨c • w.val, fun h =>
    w.val_notMem (inv_smul_smul c w.val ▸ hU.smul_mem c⁻¹ _ h)⟩
  one_smul w := Subtype.ext (one_smul Circle w.val)
  mul_smul c d w := Subtype.ext (mul_smul c d w.val)

instance : ContinuousSMul Circle (Compl hU) :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

instance : MulAction (Roots ![p, q] n 0) (Compl hU) where
  smul ζ w := ⟨ζ • w.val, fun h =>
    w.val_notMem (inv_smul_smul ζ w.val ▸ hU.roots_smul_mem ζ⁻¹ _ h)⟩
  one_smul w := Subtype.ext (one_smul _ w.val)
  mul_smul c d w := Subtype.ext (mul_smul c d w.val)

instance : SMulCommClass (Roots ![p, q] n 0) Circle (Compl hU) :=
  ⟨fun ζ c w => Subtype.ext (smul_comm ζ c w.val)⟩

theorem continuous_roots_smul (ζ : Roots ![p, q] n 0) : Continuous fun w : Compl hU => ζ • w :=
  ((RotVariety.continuous_roots_smul 0 ζ).comp continuous_subtype_val).subtype_mk _

/-- **The circle acts freely on `W - U`.** -/
theorem free (c : Circle) (w : Compl hU) (h : c • w = w) : c = 1 := by
  by_contra hc
  exact w.2 (hU.fixed_mem _ ((smul_eq_self_iff hc w.val).1 (congrArg val h)))

/-- The embedding `W_q^{4n-1} → W - U`. -/
def incl (w : RotVariety (fun _ : Unit => q) n) : Compl hU :=
  ⟨RotVariety.incl (NeZero.ne p) w, fun h => hU.base_ne_zero _ h rfl⟩

theorem continuous_incl : Continuous (incl hU) :=
  (RotVariety.continuous_incl (NeZero.ne p)).subtype_mk _

theorem incl_smul (c : Circle) (w : RotVariety (fun _ : Unit => q) n) :
    incl hU (c • w) = c • incl hU w := rfl

theorem incl_injective : Function.Injective (incl hU) := fun _ _ h =>
  RotVariety.incl_injective (NeZero.ne p) (congrArg val h)

end Compl

/-- **The orbit space** `X = (W - U)/S¹` (Bredon, *Introduction to Compact Transformation Groups*,
p. 392). -/
abbrev OrbitSpace : Type := orbitRel.Quotient Circle (Compl hU)

/-- The orbit of a point of `W - U`. -/
def OrbitSpace.mk (w : Compl hU) : OrbitSpace hU := circleProj (Compl hU) w

/-- **The action of `ℤ_p` on `X`**, `ζ · [w] = [ζ w]`. -/
instance : MulAction (Roots ![p, q] n 0) (OrbitSpace hU) where
  smul ζ := Quotient.map (ζ • ·) (by
    rintro _ w ⟨c, rfl⟩
    exact ⟨c, (smul_comm ζ c w).symm⟩)
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h w => exact congrArg (OrbitSpace.mk hU) (one_smul _ w)
  mul_smul c d x := by
    induction x using Quotient.inductionOn with
    | h w => exact congrArg (OrbitSpace.mk hU) (mul_smul c d w)

theorem roots_smul_mk (ζ : Roots ![p, q] n 0) (w : Compl hU) :
    ζ • OrbitSpace.mk hU w = OrbitSpace.mk hU (ζ • w) := rfl

instance : ContinuousConstSMul (Roots ![p, q] n 0) (OrbitSpace hU) :=
  ⟨fun ζ => (continuous_quotient_mk'.comp (Compl.continuous_roots_smul hU ζ)).quotient_lift _⟩

/-- **The fixed set** `F = F(ℤ_p, X)` (Bredon, *Introduction to Compact Transformation Groups*,
p. 392). -/
abbrev FixedSet : Set (OrbitSpace hU) := fixedPoints (Roots ![p, q] n 0) (OrbitSpace hU)

/-- An orbit is fixed under `ℤ_p`, `p > 1`, if and only if `u = 0` on it. -/
theorem mk_mem_fixedSet_iff (hp : 1 < p) (w : Compl hU) :
    OrbitSpace.mk hU w ∈ FixedSet hU ↔ w.val.base 0 = 0 := by
  refine ⟨fun h => ?_, fun h ζ => congrArg (OrbitSpace.mk hU)
    (Subtype.ext (roots_smul_eq_self h ζ))⟩
  obtain ⟨ζ, hζ⟩ := exists_root_forall hp
  obtain ⟨c, hc⟩ := Quotient.exact (h ζ)
  exact hζ _ (congrArg (fun x : Compl hU => x.val.base 0) hc).symm

/-- The map `W_q^{4n-1}/S¹ → X` of the embedding `W_q^{4n-1} ⊂ W - U`. -/
abbrev inclQuotient :
    C(orbitRel.Quotient Circle (RotVariety (fun _ : Unit => q) n), OrbitSpace hU) :=
  circleQuotientMap (Compl.continuous_incl hU) (Compl.incl_smul hU)

theorem inclQuotient_mem (hp : 1 < p)
    (b : orbitRel.Quotient Circle (RotVariety (fun _ : Unit => q) n)) :
    inclQuotient hU b ∈ FixedSet hU := by
  induction b using Quotient.inductionOn with
  | h w => exact (mk_mem_fixedSet_iff hU hp (Compl.incl hU w)).2 rfl

/-- **The fixed set is `W_q^{4n-1}/S¹`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 392): the embedding `W_q^{4n-1} ⊂ W - U` induces a homeomorphism `W_q^{4n-1}/S¹ ≈ F`. -/
def fixedHomeomorph (hp : 1 < p) :
    orbitRel.Quotient Circle (RotVariety (fun _ : Unit => q) n) ≃ₜ FixedSet hU :=
  have : T2Space (OrbitSpace hU) := t2Space_orbitRel_quotient
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun b => (⟨inclQuotient hU b, inclQuotient_mem hU hp b⟩ : FixedSet hU)) ⟨fun b b' h => by
      induction b using Quotient.inductionOn with
      | h w =>
        induction b' using Quotient.inductionOn with
        | h w' =>
          obtain ⟨c, hc⟩ := Quotient.exact (congrArg Subtype.val h)
          exact Quotient.sound ⟨c, Compl.incl_injective hU hc⟩, by
    rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | h w =>
      obtain ⟨v, hv⟩ := exists_incl_eq (NeZero.ne p) ((mk_mem_fixedSet_iff hU hp w).1 hx)
      exact ⟨circleProj _ v, Subtype.ext (congrArg (OrbitSpace.mk hU) (Subtype.ext hv))⟩⟩)
    ((inclQuotient hU).continuous.subtype_mk _)

theorem coe_fixedHomeomorph (hp : 1 < p)
    (b : orbitRel.Quotient Circle (RotVariety (fun _ : Unit => q) n)) :
    (fixedHomeomorph hU hp b : OrbitSpace hU) = inclQuotient hU b := rfl

instance : SecondCountableTopology (RotVariety ![p, q] n) :=
  inferInstanceAs (SecondCountableTopology (Brieskorn _))

/-- **`W - U` is an integral cohomology `(4n - 1)`-sphere**, for distinct primes `p`, `q` and
`n ≥ 1` (Bredon, *Introduction to Compact Transformation Groups*, p. 392). -/
theorem isIntCohomologySphere_compl (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : 0 < n) :
    IsIntCohomologySphere (Compl hU) (4 * n - 1) := by
  obtain ⟨e, -⟩ := hU.exists_homeomorph
  have hj : IsOpenEmbedding (Subtype.val ∘ e.symm) :=
    hU.isOpen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hr : range (Subtype.val ∘ e.symm) = U := by
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hK : IsIntCohomologySphere Circle 1 :=
    isIntCohomologySphere_sphere (E := ℂ) one_ne_zero Complex.finrank_real_complex
  have := connectedSpace hq.one_le hn
  obtain ⟨w⟩ := (inferInstance : Nonempty (RotVariety (fun _ : Unit => q) n))
  have h := isIntCohomologySphere_compl_tube hj (isLocallyEuclidean hp.ne_zero hq.ne_zero)
    (by omega) (isIntCohomologySphere hp hq hpq hn) hK (by
      rw [hr]
      exact ⟨_, (Compl.incl hU w).2⟩)
  rw [hr] at h
  exact h

end TopComb.RotVariety
