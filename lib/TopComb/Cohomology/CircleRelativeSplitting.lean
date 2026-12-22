module

public import TopComb.Cohomology.CircleRelativeInvariants

/-!
# Equality in the parity bound from compatible splittings

The kernel and cokernel description of relative cohomology turns a
compatible direct sum decomposition of the two absolute cohomology
groups into one for the pair. This suffices for the Künneth dimension
calculation even if the absolute groups are infinite dimensional.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module

namespace TopComb.CircleRelative

variable {k : Type} [Field k]

section Comparison

variable {M N P Q R S : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]
    [Module k M] [Module k N] [Module k P] [Module k Q] [Module k R] [Module k S]

/-- Two linear maps related by isomorphisms of source and target. -/
def Equivalent (u : M →ₗ[k] N) (v : P →ₗ[k] Q) : Prop :=
  ∃ (e : M ≃ₗ[k] P) (f : N ≃ₗ[k] Q), ∀ x, v (e x) = f (u x)

variable {u : M →ₗ[k] N} {v : P →ₗ[k] Q} {w : R →ₗ[k] S}

theorem Equivalent.trans (h : Equivalent u v) (h' : Equivalent v w) : Equivalent u w := by
  obtain ⟨e,f,he⟩ := h
  obtain ⟨a,b,ha⟩ := h'
  refine ⟨e.trans a,f.trans b,fun x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ha, he]

theorem Equivalent.prod (h : Equivalent u v) (w : R →ₗ[k] S) :
    Equivalent (u.prodMap w) (v.prodMap w) := by
  obtain ⟨e,f,he⟩ := h
  refine ⟨e.prodCongr (.refl k _),f.prodCongr (.refl k _),fun x => ?_⟩
  exact Prod.ext (he _) rfl

theorem Equivalent.delete [Subsingleton M] [Subsingleton N] (u : M →ₗ[k] N) (v : P →ₗ[k] Q) :
    Equivalent v (u.prodMap v) := by
  let : Unique M := uniqueOfSubsingleton 0
  let : Unique N := uniqueOfSubsingleton 0
  exact ⟨LinearEquiv.uniqueProd.symm,LinearEquiv.uniqueProd.symm,
    fun _ => Prod.ext (Subsingleton.elim _ _) rfl⟩

private theorem Equivalent.ker (h : Equivalent u v) :
    Nonempty (LinearMap.ker v ≃ₗ[k] LinearMap.ker u) := by
  obtain ⟨e,f,he⟩ := h
  exact ⟨(kerEquiv e f he).symm⟩

private theorem Equivalent.coker (h : Equivalent u v) :
    Nonempty (Coker v ≃ₗ[k] Coker u) := by
  obtain ⟨e,f,he⟩ := h
  exact ⟨(cokerEquiv e f he).symm⟩

private theorem Equivalent.ker_prod (h : Equivalent (u.prodMap v) w) :
    Nonempty (LinearMap.ker w ≃ₗ[k] LinearMap.ker u × LinearMap.ker v) := by
  obtain ⟨e⟩ := h.ker
  exact ⟨e.trans ((LinearEquiv.ofEq _ _ (u.ker_prodMap v)).trans (u.ker.prodEquiv v.ker))⟩

private theorem Equivalent.coker_prod (h : Equivalent (u.prodMap v) w) :
    Nonempty (Coker w ≃ₗ[k] Coker u × Coker v) := by
  obtain ⟨e⟩ := h.coker
  let q := u.range.mkQ.prodMap v.range.mkQ
  have eq : (u.prodMap v).range = q.ker := by
    rw [LinearMap.range_prodMap, LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact ⟨e.trans ((Submodule.quotEquivOfEq _ _ eq).trans (q.quotKerEquivOfSurjective
    (u.range.mkQ_surjective.prodMap v.range.mkQ_surjective)))⟩

end Comparison

section Relative

open PairLocalization

variable {S T : TopPair.{0}}

variable (k S) in
private theorem split_zero :
    Nonempty (LinearMap.ker (pull (ModuleCat.of k k) S.map 0) ≃ₗ[k] Coh k S 0) := by
  let j := (forget (ModuleCat.of k k) S 0).codRestrict (LinearMap.ker (pull (ModuleCat.of k k) S.map 0))
    (fun x => restrict_forget x)
  refine ⟨(LinearEquiv.ofBijective j ⟨(injective_iff_map_eq_zero _).mpr
    (fun x hx => forget_zero_inj (congrArg Subtype.val hx)),?_⟩).symm⟩
  intro x
  obtain ⟨z,hz⟩ := lift_forget (show pull (ModuleCat.of k k) S.map 0 x.val = 0 from x.2)
  exact ⟨z,Subtype.ext hz⟩

variable (lo : ∀ i, i < 2 → Equivalent (pull (ModuleCat.of k k) T.map i) (pull (ModuleCat.of k k) S.map i))
    (hi : ∀ i, Equivalent ((pull (ModuleCat.of k k) S.map i).prodMap (pull (ModuleCat.of k k) T.map (i+2)))
      (pull (ModuleCat.of k k) S.map (i+2)))

include lo in
private theorem split_small (i : ℕ) (hi : i < 2) :
    Nonempty (Coh k S i ≃ₗ[k] Coh k T i) := by
  interval_cases i
  · obtain ⟨a⟩ := split_zero k S
    obtain ⟨b⟩ := split_zero k T
    obtain ⟨e⟩ := (lo 0 (by decide)).ker
    exact ⟨(a.symm.trans e).trans b⟩
  · obtain ⟨a⟩ := split_relative k S 0
    obtain ⟨b⟩ := split_relative k T 0
    obtain ⟨e⟩ := (lo 1 (by decide)).ker
    obtain ⟨f⟩ := (lo 0 (by decide)).coker
    exact ⟨(a.symm.trans (e.prodCongr f)).trans b⟩

include lo hi in
/-- A compatible two-step decomposition of the absolute groups implies
the same decomposition on relative groups. -/
theorem split_step (i : ℕ) :
    Nonempty (Coh k S (i+2) ≃ₗ[k] Coh k S i × Coh k T (i+2)) := by
  obtain ⟨a⟩ := split_relative k S (i+1)
  obtain ⟨b⟩ := split_relative k T (i+1)
  obtain ⟨e⟩ := (hi i).ker_prod
  cases i with
  | zero =>
    obtain ⟨c⟩ := split_zero k S
    obtain ⟨f⟩ := (lo 1 (by decide)).coker
    exact ⟨((a.symm.trans (e.prodCongr f)).trans
      (LinearEquiv.prodAssoc k _ _ _)).trans (c.prodCongr b)⟩
  | succ i =>
    obtain ⟨c⟩ := split_relative k S i
    obtain ⟨f⟩ := (hi i).coker_prod
    exact ⟨((a.symm.trans (e.prodCongr f)).trans
      (LinearEquiv.prodProdProdComm k _ _ _ _)).trans (c.prodCongr b)⟩

include lo hi in
/-- The dimension formula in each parity from the absolute splitting
and degreewise finite dimensionality of the input pair. -/
theorem finrank_of_split (hT : ∀ i, FiniteDimensional k (Coh k T i)) (n : ℕ) :
    FiniteDimensional k (Coh k S n) ∧
      finrank k (Coh k S n) = parity (fun i => finrank k (Coh k T i)) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    obtain ⟨e⟩ := split_small lo 0 (by decide)
    exact ⟨Module.Finite.equiv e.symm, by simpa [parity, Finset.sum_filter] using e.finrank_eq⟩
  | one =>
    obtain ⟨e⟩ := split_small lo 1 (by decide)
    exact ⟨Module.Finite.equiv e.symm,
      by simpa [parity, Finset.sum_filter, Finset.sum_range_succ] using e.finrank_eq⟩
  | more i ih _ =>
    obtain ⟨e⟩ := split_step lo hi i
    have := ih.1
    exact ⟨Module.Finite.equiv e.symm,
      by rw [e.finrank_eq, finrank_prod (R := k), parity_step, ih.2]⟩

end Relative

end TopComb.CircleRelative
