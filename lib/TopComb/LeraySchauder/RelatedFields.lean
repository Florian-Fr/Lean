module

public import TopComb.LeraySchauder.IsolatedZeros
public import TopComb.LeraySchauder.OrbitTypeWinding
import TopComb.LeraySchauder.Degree

/-!
# Pairs of equivariant fields that are homotopic on a closed set

A group `G` acts by linear isometries on the Euclidean spaces `V` and `W` and on an inner product
space `E` of arbitrary dimension. Compact maps `A` and `A'` from `V × E` to `W × E` give fields
`(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))`. The structure `TopComb.LeraySchauder.RelatedFields` contains
the assumptions of the comparison theorems for two such fields: they are equivariant without zeros
on the frontier of a bounded open invariant set `Ω`, and equivariantly homotopic, without zeros, on
the part of the frontier in a closed invariant set `N`.

* `TopComb.LeraySchauder.RelatedFields.comp`: restriction of the group;
* `TopComb.LeraySchauder.RelatedFields.fixed`: restriction to the vectors fixed by a subgroup `H`,
  with the action of `N(H) / H`;
* `TopComb.LeraySchauder.RelatedFields.rowWinding_eq_of_subset`: the winding numbers on the vectors
  fixed by `H` agree if all points of `Ω` fixed by `H` belong to `N`;
* `TopComb.LeraySchauder.RelatedFields.const`: comparison with a constant field without zeros.
-/

@[expose] public section

noncomputable section

open Set Metric Module Filter TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

variable {G V W E : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Two equivariant fields that are homotopic on a closed set.** The compact maps `A` and `A'`
from `V × E` to `W × E` give equivariant fields `(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))` on the closure
of the bounded open invariant set `Ω`, without zeros on the frontier. On the part of the frontier in
the closed invariant set `N` there is an equivariant homotopy of such fields between them. -/
structure RelatedFields (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (σ : G →* (E ≃ₗᵢ[ℝ] E))
    (Ω N : Set (V × E)) (A A' : V × E → W × E) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  smul_mem : ∀ g, ∀ p ∈ Ω, (τ g p.1, σ g p.2) ∈ Ω
  isClosed : IsClosed N
  smul_mem_closed : ∀ g, ∀ p ∈ N, (τ g p.1, σ g p.2) ∈ N
  compact : IsCompactMapOn A (closure Ω)
  compact' : IsCompactMapOn A' (closure Ω)
  equivariant : ∀ g, ∀ p ∈ closure Ω, A (τ g p.1, σ g p.2) = (ρ g (A p).1, σ g (A p).2)
  equivariant' : ∀ g, ∀ p ∈ closure Ω, A' (τ g p.1, σ g p.2) = (ρ g (A' p).1, σ g (A' p).2)
  ne_zero : ∀ p ∈ frontier Ω, ((A p).1, p.2 - (A p).2) ≠ 0
  ne_zero' : ∀ p ∈ frontier Ω, ((A' p).1, p.2 - (A' p).2) ≠ 0
  homotopy : ∃ Λ : ℝ × (V × E) → W × E, IsCompactMapOn Λ (Icc 0 1 ×ˢ (N ∩ frontier Ω)) ∧
    (∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N ∩ frontier Ω,
      Λ (t, τ g p.1, σ g p.2) = (ρ g (Λ (t, p)).1, σ g (Λ (t, p)).2)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N ∩ frontier Ω, ((Λ (t, p)).1, p.2 - (Λ (t, p)).2) ≠ 0) ∧
    (∀ p ∈ N ∩ frontier Ω, Λ (0, p) = A p) ∧ ∀ p ∈ N ∩ frontier Ω, Λ (1, p) = A' p

/-- The restriction of a map from `V × E` to `W × E` to subspaces, for the vectors fixed by `H`. -/
def fixedMap (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (σ : G →* (E ≃ₗᵢ[ℝ] E))
    (H : Subgroup G) (A : V × E → W × E) (p : fixedVec τ H × fixedVec σ H) :
    fixedVec ρ H × fixedVec σ H :=
  (toSubmodule _ (A (p.1, p.2)).1, toSubmodule _ (A (p.1, p.2)).2)

/-- The part of a set in the vectors fixed by `H`. -/
def fixedPart (τ : G →* (V ≃ₗᵢ[ℝ] V)) (σ : G →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup G) (Ω : Set (V × E)) :
    Set (fixedVec τ H × fixedVec σ H) :=
  {p | ((p.1 : V), (p.2 : E)) ∈ Ω}

namespace RelatedFields

variable {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)}
  {Ω N : Set (V × E)} {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')

include h

/-- The relation is symmetric. -/
theorem symm : RelatedFields τ ρ σ Ω N A' A := by
  obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := h.homotopy
  have hs : MapsTo (fun p : ℝ × (V × E) => (1 - p.1, p.2)) (Icc (0 : ℝ) 1 ×ˢ (N ∩ frontier Ω))
      (Icc (0 : ℝ) 1 ×ˢ (N ∩ frontier Ω)) := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨h.isOpen, h.isBounded, h.smul_mem, h.isClosed, h.smul_mem_closed, h.compact', h.compact,
    h.equivariant', h.equivariant, h.ne_zero', h.ne_zero, fun p => Λ (1 - p.1, p.2),
    h1.comp (by fun_prop) hs, fun g t ht p hp => h2 g _ (hi t ht) p hp,
    fun t ht p hp => h3 _ (hi t ht) p hp, fun p hp => by simpa using h5 p hp,
    fun p hp => by simpa using h4 p hp⟩

/-- Restriction to the action of a group along a homomorphism. -/
theorem comp {Q : Type*} [Group Q] (f : Q →* G) :
    RelatedFields (τ.comp f) (ρ.comp f) (σ.comp f) Ω N A A' := by
  obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := h.homotopy
  exact ⟨h.isOpen, h.isBounded, fun g => h.smul_mem (f g), h.isClosed,
    fun g => h.smul_mem_closed (f g), h.compact, h.compact', fun g => h.equivariant (f g),
    fun g => h.equivariant' (f g), h.ne_zero, h.ne_zero', Λ, h1, fun g => h2 (f g), h3, h4, h5⟩

/-- An equivariant map takes fixed vectors to fixed vectors. -/
theorem map_mem {H : Subgroup G} {p : V × E} (hp : p ∈ closure Ω) (h1 : p.1 ∈ fixedVec τ H)
    (h2 : p.2 ∈ fixedVec σ H) : (A p).1 ∈ fixedVec ρ H ∧ (A p).2 ∈ fixedVec σ H := by
  have key (g : G) (hg : g ∈ H) : A p = (ρ g (A p).1, σ g (A p).2) := by
    rw [← h.equivariant g p hp, h1 g hg, h2 g hg]
  exact ⟨fun g hg => (congrArg Prod.fst (key g hg)).symm,
    fun g hg => (congrArg Prod.snd (key g hg)).symm⟩

/-- **Restriction to fixed vectors.** The restrictions of the fields to the vectors fixed by `H` are
equivariant under `N(H) / H` and homotopic on the part of `N`. -/
theorem fixed (H : Subgroup G) :
    RelatedFields (weylRep τ H) (weylRep ρ H) (weylRep σ H) (fixedPart τ σ H Ω) (fixedPart τ σ H N)
      (fixedMap τ ρ σ H A) (fixedMap τ ρ σ H A') := by
  have hκ : Continuous fun p : fixedVec τ H × fixedVec σ H => ((p.1 : V), (p.2 : E)) := by fun_prop
  have hcl : MapsTo (fun p : fixedVec τ H × fixedVec σ H => ((p.1 : V), (p.2 : E)))
      (closure (fixedPart τ σ H Ω)) (closure Ω) := hκ.closure_preimage_subset Ω
  have hfr : MapsTo (fun p : fixedVec τ H × fixedVec σ H => ((p.1 : V), (p.2 : E)))
      (frontier (fixedPart τ σ H Ω)) (frontier Ω) := hκ.frontier_preimage_subset Ω
  have hcomp {X : Type _} [TopologicalSpace X] {s : Set X} {B : X → W × E} (hB : IsCompactMapOn B s)
      (hm : ∀ x ∈ s, (B x).1 ∈ fixedVec ρ H ∧ (B x).2 ∈ fixedVec σ H) :
      IsCompactMapOn (fun x => (toSubmodule (fixedVec ρ H) (B x).1,
        toSubmodule (fixedVec σ H) (B x).2)) s :=
    ((hB.continuous_comp continuous_fst).toSubmodule (isClosed_fixedVec H)
      fun x hx => (hm x hx).1).prodMk ((hB.continuous_comp continuous_snd).toSubmodule
        (isClosed_fixedVec H) fun x hx => (hm x hx).2)
  have hne {b : W × E} {y : fixedVec σ H} (hb : b.1 ∈ fixedVec ρ H ∧ b.2 ∈ fixedVec σ H)
      (h0 : (b.1, (y : E) - b.2) ≠ 0) :
      (toSubmodule (fixedVec ρ H) b.1, y - toSubmodule (fixedVec σ H) b.2) ≠ 0 := by
    intro h1
    rw [toSubmodule_of_mem hb.1, toSubmodule_of_mem hb.2] at h1
    exact h0 (Prod.ext (congrArg Subtype.val (Prod.ext_iff.1 h1).1)
      (congrArg Subtype.val (Prod.ext_iff.1 h1).2))
  have heq (g : Subgroup.normalizer (H : Set G)) {b b' : W × E}
      (hb : b.1 ∈ fixedVec ρ H ∧ b.2 ∈ fixedVec σ H) (h0 : b' = (ρ g b.1, σ g b.2)) :
      (toSubmodule (fixedVec ρ H) b'.1, toSubmodule (fixedVec σ H) b'.2) =
        (weylRep ρ H (QuotientGroup.mk g) (toSubmodule (fixedVec ρ H) b.1),
          weylRep σ H (QuotientGroup.mk g) (toSubmodule (fixedVec σ H) b.2)) := by
    subst h0
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (toSubmodule (fixedVec ρ H) (ρ g b.1) : W) = ρ g (toSubmodule (fixedVec ρ H) b.1)
      rw [coe_toSubmodule_of_mem hb.1,
        coe_toSubmodule_of_mem (apply_mem_fixedVec_of_mem_normalizer ρ H g.2 hb.1)]
    · change (toSubmodule (fixedVec σ H) (σ g b.2) : E) = σ g (toSubmodule (fixedVec σ H) b.2)
      rw [coe_toSubmodule_of_mem hb.2,
        coe_toSubmodule_of_mem (apply_mem_fixedVec_of_mem_normalizer σ H g.2 hb.2)]
  obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := h.homotopy
  have hΛm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : V × E) (hp : p ∈ N ∩ frontier Ω)
      (hp1 : p.1 ∈ fixedVec τ H) (hp2 : p.2 ∈ fixedVec σ H) :
      (Λ (t, p)).1 ∈ fixedVec ρ H ∧ (Λ (t, p)).2 ∈ fixedVec σ H := by
    have key (g : G) (hg : g ∈ H) : Λ (t, p) = (ρ g (Λ (t, p)).1, σ g (Λ (t, p)).2) := by
      rw [← h2 g t ht p hp, hp1 g hg, hp2 g hg]
    exact ⟨fun g hg => (congrArg Prod.fst (key g hg)).symm,
      fun g hg => (congrArg Prod.snd (key g hg)).symm⟩
  have hm (p) (hp : p ∈ closure (fixedPart τ σ H Ω)) := h.map_mem (H := H) (hcl hp) p.1.2 p.2.2
  have hm' (p) (hp : p ∈ closure (fixedPart τ σ H Ω)) :=
    h.symm.map_mem (H := H) (hcl hp) p.1.2 p.2.2
  refine ⟨h.isOpen.preimage hκ, ?_, fun q p hp => QuotientGroup.induction_on q fun g =>
      h.smul_mem g _ hp, h.isClosed.preimage hκ, fun q p hp => QuotientGroup.induction_on q
      fun g => h.smul_mem_closed g _ hp, hcomp (h.compact.comp hκ.continuousOn hcl) hm,
    hcomp (h.compact'.comp hκ.continuousOn hcl) hm', fun q p hp => QuotientGroup.induction_on q
      fun g => heq g (hm p hp) (h.equivariant g _ (hcl hp)), fun q p hp =>
      QuotientGroup.induction_on q fun g => heq g (hm' p hp) (h.equivariant' g _ (hcl hp)),
    fun p hp => hne (hm p (frontier_subset_closure hp)) (h.ne_zero _ (hfr hp)),
    fun p hp => hne (hm' p (frontier_subset_closure hp)) (h.ne_zero' _ (hfr hp)),
    fun p => (toSubmodule (fixedVec ρ H) (Λ (p.1, p.2.1, p.2.2)).1,
      toSubmodule (fixedVec σ H) (Λ (p.1, p.2.1, p.2.2)).2), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h.isBounded
    exact isBounded_iff_forall_norm_le.2 ⟨R, fun p hp => hR _ hp⟩
  · exact hcomp (B := fun p : ℝ × (fixedVec τ H × fixedVec σ H) =>
        Λ (p.1, (p.2.1 : V), (p.2.2 : E)))
      (h1.comp (by fun_prop) fun p hp => ⟨hp.1, hp.2.1, hfr hp.2.2⟩) fun p hp =>
        hΛm _ hp.1 _ ⟨hp.2.1, hfr hp.2.2⟩ p.2.1.2 p.2.2.2
  · exact fun q t ht p hp => QuotientGroup.induction_on q fun g =>
      heq g (hΛm t ht _ ⟨hp.1, hfr hp.2⟩ p.1.2 p.2.2) (h2 g t ht _ ⟨hp.1, hfr hp.2⟩)
  · exact fun t ht p hp => hne (hΛm t ht _ ⟨hp.1, hfr hp.2⟩ p.1.2 p.2.2)
      (h3 t ht _ ⟨hp.1, hfr hp.2⟩)
  · intro p hp
    change (toSubmodule (fixedVec ρ H) (Λ (0, (p.1 : V), (p.2 : E))).1,
      toSubmodule (fixedVec σ H) (Λ (0, (p.1 : V), (p.2 : E))).2) = _
    rw [h4 _ ⟨hp.1, hfr hp.2⟩]
    rfl
  · intro p hp
    change (toSubmodule (fixedVec ρ H) (Λ (1, (p.1 : V), (p.2 : E))).1,
      toSubmodule (fixedVec σ H) (Λ (1, (p.1 : V), (p.2 : E))).2) = _
    rw [h5 _ ⟨hp.1, hfr hp.2⟩]
    rfl

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- The winding number on the vectors fixed by `H` as the winding number of the restricted field,
for the action of a group `Q` on the spaces of fixed vectors. -/
theorem rowWinding_fixed {H : Subgroup G} {Q : Type*} [Group Q]
    (f : Q →* (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))))
    (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) :
    rowWinding ((weylRep σ H).comp f)
      (botEquiv ((weylRep τ H).comp f) ((weylRep ρ H).comp f) L) (fixedMap τ ρ σ H A)
        (fixedPart τ σ H Ω) = rowWinding σ L A Ω := by
  have h1 := (h.fixed H).comp f
  rw [rowWinding_bot L h1.isOpen h1.isBounded h1.compact h1.ne_zero]
  rfl

omit [FiniteDimensional ℝ W] in
/-- The winding number of the field, where `V` and `W` are identified by `S`, is the row of the
trivial group. -/
theorem rowWinding_botEquiv (S : V ≃L[ℝ] W) : rowWinding σ (botEquiv τ ρ S) A Ω =
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω :=
  rowWinding_bot S h.isOpen h.isBounded h.compact h.ne_zero

/-- **Relative degree formula** for related fields and a finite group, see
`TopComb.LeraySchauder.exists_rowWinding_sub_eq_sum`. -/
theorem exists_sub_eq_sum [Finite G] {ι : Type*} [Fintype ι] {K : ι → Subgroup G}
    (D : ∀ i, IsotropyModel τ ρ (K i))
    (hd : ∀ p ∈ Ω, p ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
      finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))
    (hK : ∀ p ∈ Ω, p ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) =
      finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) →
        ∃ i, ∃ g : G, isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 =
          (K i).map (MulAut.conj g).toMonoidHom) :
    ∃ b : ι → ℤ, ∀ (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H),
      rowWinding σ L A Ω - rowWinding σ L A' Ω = ∑ i, b i * (D i).orbitCoeff L := by
  obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := h.homotopy
  exact exists_rowWinding_sub_eq_sum D h.isOpen h.isBounded h.smul_mem h.isClosed h.smul_mem_closed
    hd hK h.compact h.compact' h.equivariant h.equivariant' h.ne_zero h.ne_zero' h1 h2 h3 h4 h5

/-- If all points of `Ω` fixed by `H` belong to `N`, the winding numbers on the vectors fixed by `H`
agree. -/
theorem rowWinding_eq_of_subset {H : Subgroup G}
    (hN : ∀ p ∈ Ω, p.1 ∈ fixedVec τ H → p.2 ∈ fixedVec σ H → p ∈ N)
    (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) : rowWinding σ L A Ω = rowWinding σ L A' Ω := by
  let f : Unit →* (Subgroup.normalizer (H : Set G) ⧸
    H.subgroupOf (Subgroup.normalizer (H : Set G))) := 1
  have h1 := (h.fixed H).comp f
  have hN' (p) (hp : p ∈ fixedPart τ σ H Ω) : p ∈ fixedPart τ σ H N := hN _ hp p.1.2 p.2.2
  obtain ⟨b, hb⟩ := h1.exists_sub_eq_sum (ι := Empty) (K := fun i => i.elim) (fun i => i.elim)
    (fun p hp hpN => (hpN (hN' p hp)).elim) (fun p hp hpN => (hpN (hN' p hp)).elim)
  have h2 := hb ⊥ (botEquiv _ _ L)
  rw [h.rowWinding_fixed f L, h.symm.rowWinding_fixed f L, Finset.univ_eq_empty, Finset.sum_empty]
    at h2
  exact sub_eq_zero.1 h2

omit [FiniteDimensional ℝ W] in
/-- The winding number of a field without zeros on the closure of `Ω` is zero. -/
theorem windingNumber_eq_zero (S : V ≃L[ℝ] W)
    (h0 : ∀ p ∈ closure Ω, ((A p).1, p.2 - (A p).2) ≠ 0) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω = 0 := by
  refine windingNumber_eq_zero_of_forall_ne h.isOpen h.isBounded ?_ fun p hp h1 => h0 p hp
    (Prod.ext ((map_eq_zero_iff _ S.symm.injective).1 (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2)
  have h1 : IsCompactMapOn (Prod.fst : V × E → V) (closure Ω) :=
    ⟨continuousOn_fst, _, (LipschitzWith.prod_fst.isBounded_image
      h.isBounded.closure).isCompact_closure, fun p hp => subset_closure ⟨p, hp, rfl⟩⟩
  refine ((h1.sub ((h.compact.continuous_comp continuous_fst).continuous_comp
    S.symm.continuous)).prodMk (h.compact.continuous_comp continuous_snd)).congr fun p _ => ?_
  exact Prod.ext rfl (sub_sub_cancel _ _)

omit [FiniteDimensional ℝ W] in
/-- The winding number on the vectors fixed by `H` of a field without zeros is zero. -/
theorem rowWinding_eq_zero {H : Subgroup G} (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H)
    (h0 : ∀ p ∈ closure Ω, ((A p).1, p.2 - (A p).2) ≠ 0) : rowWinding σ L A Ω = 0 := by
  have h1 := h.fixed H
  rw [← h.rowWinding_fixed (MonoidHom.id _) L]
  refine (rowWinding_bot (τ := weylRep τ H) (ρ := weylRep ρ H) (σ := weylRep σ H) L h1.isOpen
    h1.isBounded h1.compact h1.ne_zero).trans (h1.windingNumber_eq_zero L fun p hp h2 => ?_)
  have hκ : Continuous fun p : fixedVec τ H × fixedVec σ H => ((p.1 : V), (p.2 : E)) := by fun_prop
  have hp' : ((p.1 : V), (p.2 : E)) ∈ closure Ω := hκ.closure_preimage_subset Ω hp
  have hm := h.map_mem (H := H) hp' p.1.2 p.2.2
  refine h0 _ hp' (Prod.ext ?_ ?_)
  · have h3 := congrArg Subtype.val (Prod.ext_iff.1 h2).1
    change (toSubmodule (fixedVec ρ H) (A ((p.1 : V), (p.2 : E))).1 : W) = 0 at h3
    rwa [coe_toSubmodule_of_mem hm.1] at h3
  · have h3 := congrArg Subtype.val (Prod.ext_iff.1 h2).2
    change (p.2 : E) - (toSubmodule (fixedVec σ H) (A ((p.1 : V), (p.2 : E))).2 : E) = 0 at h3
    rwa [coe_toSubmodule_of_mem hm.2] at h3

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The comparison of a field with a constant field `(x, y) ↦ (w, y)`, where `w ≠ 0` is fixed by the
group, relative to the empty set. -/
theorem const {w : W} (hw : ∀ g, ρ g w = w) (hw0 : w ≠ 0) :
    RelatedFields τ ρ σ Ω ∅ A fun _ => (w, 0) where
  isOpen := h.isOpen
  isBounded := h.isBounded
  smul_mem := h.smul_mem
  isClosed := isClosed_empty
  smul_mem_closed := fun _ _ hp => hp.elim
  compact := h.compact
  compact' := IsCompactMapOn.const _
  equivariant := h.equivariant
  equivariant' := fun g _ _ => Prod.ext (hw g).symm (map_zero (σ g)).symm
  ne_zero := h.ne_zero
  ne_zero' := fun _ _ h1 => hw0 (Prod.ext_iff.1 h1).1
  homotopy := by
    rw [empty_inter]
    refine ⟨fun _ => 0, IsCompactMapOn.const _, ?_, ?_, ?_, ?_⟩ <;> simp

end RelatedFields

end TopComb.LeraySchauder
