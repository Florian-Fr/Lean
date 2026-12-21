module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.InductiveDimension.Classes

/-!
# The prime spectrum of the ring of locally constant functions

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (4.11), (4.13)(i), p. 254: for a
compact, totally disconnected Hausdorff space `X` and a field `K`, the map
`F : X → Spec C(X, K)`, `x ↦ {f | f(x) = 0}`, is a homeomorphism (`K` discrete, so that
`C(X, K)` is the ring `LocallyConstant X K`). The book proves it for `K = ℚ`.

* `TopComb.LocallyConstantSpectrum.pointPrime x`: the prime ideal `{f | f(x) = 0}`.
* `TopComb.LocallyConstantSpectrum.exists_eq_pointPrime`: every prime ideal is of this form
  (compactness and the idempotents `f · f⁻¹`).
* `TopComb.LocallyConstantSpectrum.pointPrimeHomeomorph`: `F` as a homeomorphism.
-/

@[expose] public section

open Topology TopologicalSpace

namespace TopComb

namespace LocallyConstantSpectrum

variable (X : Type*) [TopologicalSpace X] (K : Type*) [Field K]

/-- tom Dieck IV (4.11): the prime ideal `F(x) = {f | f(x) = 0}` of `C(X, K)`. -/
def pointPrime (x : X) : PrimeSpectrum (LocallyConstant X K) :=
  ⟨RingHom.ker (LocallyConstant.evalRingHom x), RingHom.ker_isPrime _⟩

variable {X K}

@[simp]
lemma mem_pointPrime {x : X} {f : LocallyConstant X K} :
    f ∈ (pointPrime X K x).asIdeal ↔ f x = 0 :=
  Iff.rfl

/-- The idempotent `f · f⁻¹`, the characteristic function of the support of `f`. -/
noncomputable def supportIdem (f : LocallyConstant X K) : LocallyConstant X K :=
  f * f.map (·⁻¹)

open scoped Classical in
lemma supportIdem_apply (f : LocallyConstant X K) (x : X) :
    supportIdem f x = if f x = 0 then 0 else 1 := by
  simp only [supportIdem, LocallyConstant.coe_mul, Pi.mul_apply, LocallyConstant.map_apply,
    Function.comp_apply]
  split_ifs with h
  · simp [h]
  · exact mul_inv_cancel₀ h

open scoped Classical in
lemma supportIdem_apply_eq_zero (f : LocallyConstant X K) (x : X) :
    supportIdem f x = 0 ↔ f x = 0 := by
  rw [supportIdem_apply]
  split_ifs with h <;> simp [h]

lemma supportIdem_mem {I : Ideal (LocallyConstant X K)} {f : LocallyConstant X K} (hf : f ∈ I) :
    supportIdem f ∈ I :=
  I.mul_mem_right _ hf

/-- Every element of a proper ideal vanishes somewhere. -/
lemma exists_eq_zero_of_mem {I : Ideal (LocallyConstant X K)} (hI : I ≠ ⊤)
    {f : LocallyConstant X K} (hf : f ∈ I) : ∃ x, f x = 0 := by
  by_contra! h
  refine hI ((Ideal.eq_top_iff_one I).mpr ?_)
  have : supportIdem f = 1 := by
    ext x
    classical
    rw [supportIdem_apply]
    simp [h x]
  exact this ▸ supportIdem_mem hf

/-- Two elements of an ideal have a common element of the ideal with zero set the intersection of
their zero sets. -/
lemma exists_mem_zeroSet_eq {I : Ideal (LocallyConstant X K)} {f g : LocallyConstant X K}
    (hf : f ∈ I) (hg : g ∈ I) : ∃ h ∈ I, ∀ x, h x = 0 ↔ f x = 0 ∧ g x = 0 := by
  classical
  refine ⟨supportIdem f + supportIdem g - supportIdem f * supportIdem g,
    I.sub_mem (I.add_mem (supportIdem_mem hf) (supportIdem_mem hg))
      (I.mul_mem_right _ (supportIdem_mem hf)), fun x => ?_⟩
  simp only [LocallyConstant.coe_sub, LocallyConstant.coe_add, LocallyConstant.coe_mul,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, supportIdem_apply]
  split_ifs with h₁ h₂ h₂ <;> simp [h₁, h₂]

lemma preimage_basicOpen (f : LocallyConstant X K) :
    pointPrime X K ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum _)) = {x | f x ≠ 0} := by
  ext x
  simp

variable [CompactSpace X]

/-- The elements of a proper ideal have a common zero (compactness). -/
lemma exists_forall_eq_zero {I : Ideal (LocallyConstant X K)} (hI : I ≠ ⊤) :
    ∃ x, ∀ f ∈ I, f x = 0 := by
  let t : I → Set X := fun f => {x | (f : LocallyConstant X K) x = 0}
  have hdir : Directed (· ⊇ ·) t := by
    intro f g
    obtain ⟨h, hh, hfg⟩ := exists_mem_zeroSet_eq f.2 g.2
    exact ⟨⟨h, hh⟩, fun x hx => ((hfg x).mp hx).1, fun x hx => ((hfg x).mp hx).2⟩
  have hne : ∀ f, (t f).Nonempty := fun f => exists_eq_zero_of_mem hI f.2
  have hcl : ∀ f, IsClosed (t f) := fun f =>
    (f : LocallyConstant X K).isLocallyConstant.isClosed_fiber _
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne
    (fun f => (hcl f).isCompact) hcl
  exact ⟨x, fun f hf => Set.mem_iInter.mp hx ⟨f, hf⟩⟩

omit [CompactSpace X] in
/-- A prime ideal of `C(X, K)` all of whose elements vanish at `x` is `F(x)`. -/
lemma eq_pointPrime_of_forall {b : PrimeSpectrum (LocallyConstant X K)} {x : X}
    (hx : ∀ f ∈ b.asIdeal, f x = 0) : b = pointPrime X K x := by
  classical
  ext f
  refine ⟨hx f, fun hf => ?_⟩
  have hf' : f x = 0 := hf
  have h0 : f * (1 - supportIdem f) = 0 := by
    ext y
    simp only [LocallyConstant.coe_mul, LocallyConstant.coe_sub, LocallyConstant.coe_one,
      Pi.mul_apply, Pi.sub_apply, Pi.one_apply, supportIdem_apply, LocallyConstant.coe_zero,
      Pi.zero_apply]
    split_ifs with h <;> simp [h]
  rcases b.isPrime.mem_or_mem (h0 ▸ b.asIdeal.zero_mem : f * (1 - supportIdem f) ∈ b.asIdeal)
    with h | h
  · exact h
  · have h1 : (1 : K) - supportIdem f x = 0 := hx _ h
    rw [supportIdem_apply] at h1
    simp [hf'] at h1

/-- tom Dieck IV (4.13)(i), first step: every prime ideal of `C(X, K)` is `F(x)` for some `x`. -/
theorem exists_eq_pointPrime (b : PrimeSpectrum (LocallyConstant X K)) :
    ∃ x, b = pointPrime X K x := by
  obtain ⟨x, hx⟩ := exists_forall_eq_zero b.isPrime.ne_top
  exact ⟨x, eq_pointPrime_of_forall hx⟩

variable [T2Space X] [TotallyDisconnectedSpace X]

/-- `F` is injective: clopen sets separate the points. -/
theorem pointPrime_injective : Function.Injective (pointPrime X K) := by
  intro x y hxy
  by_contra hne
  obtain ⟨U, hU, hxU, hUy⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (Set.mem_compl_singleton_iff.mpr hne) isOpen_compl_singleton
  have hy : LocallyConstant.charFn K hU ∈ (pointPrime X K y).asIdeal := by
    rw [mem_pointPrime, LocallyConstant.charFn_eq_zero]
    exact fun h => hUy h rfl
  rw [← hxy, mem_pointPrime, LocallyConstant.charFn_eq_zero] at hy
  exact hy hxU

theorem pointPrime_bijective : Function.Bijective (pointPrime X K) :=
  ⟨pointPrime_injective, fun b => (exists_eq_pointPrime b).imp fun _ h => h.symm⟩

omit [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] in
theorem continuous_pointPrime : Continuous (pointPrime X K) := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  rw [preimage_basicOpen]
  exact f.isLocallyConstant {0}ᶜ

theorem isOpenMap_pointPrime : IsOpenMap (pointPrime X K) := by
  refine isTopologicalBasis_isClopen.isOpenMap_iff.mpr fun U hU => ?_
  have : pointPrime X K '' U = PrimeSpectrum.basicOpen (LocallyConstant.charFn K hU) := by
    have h := (pointPrime_bijective (X := X) (K := K)).2.image_preimage
      (SetLike.coe (PrimeSpectrum.basicOpen (LocallyConstant.charFn K hU)))
    rw [preimage_basicOpen] at h
    rw [← h]
    congr 1
    ext x
    simp [LocallyConstant.charFn_eq_zero]
  rw [this]
  exact PrimeSpectrum.isOpen_basicOpen

variable (X K) in
/-- **tom Dieck IV (4.13)(i)**: for a compact, totally disconnected Hausdorff space `X` and a
field `K`, `F : X → Spec C(X, K)`, `x ↦ {f | f(x) = 0}`, is a homeomorphism. -/
noncomputable def pointPrimeHomeomorph : X ≃ₜ PrimeSpectrum (LocallyConstant X K) :=
  (Equiv.ofBijective _ pointPrime_bijective).toHomeomorphOfContinuousOpen continuous_pointPrime
    isOpenMap_pointPrime

@[simp]
lemma pointPrimeHomeomorph_apply (x : X) : pointPrimeHomeomorph X K x = pointPrime X K x := rfl

end LocallyConstantSpectrum

end TopComb
