module

public import TopComb.PosetHomology.HopfTrace
public import TopComb.AcyclicCat.HallTheorem
public import TopComb.CohenMacaulay.Poset
public import TopComb.SubgroupComplexes.EquivariantFiberLemma

/-!
# Finite groups acting on the homology of a finite poset

Let a finite group `G` act by order automorphisms on a finite poset `P`, and let `k` be a field.
Then `G` acts on the reduced homology `H̃_d(Δ(P); k)` of the order complex. If `g` maps a chain to
itself, it fixes the elements of the chain. By the Hopf trace formula the alternating sum of the
characters at `g` is therefore the reduced Euler characteristic of the poset `P^g` of the fixed
points of `g`. If `P` is the proper part of a poset `L` with least and greatest elements, this
number is the value `μ(0, 1)` of the Möbius function of `L^g`.

* `TopComb.posetHomologyRep k G P d`: the representation on `H̃_d(Δ(P); k)`.
* `TopComb.sum_character_posetHomologyRep`: the alternating sum of the characters.
* `TopComb.sum_character_posetHomologyRep_eq_mu`: the version with the Möbius function.
* `TopComb.character_posetHomologyRep`, `TopComb.character_posetHomologyRep_eq_mu`: the character in
  the top degree, if the homology in lower degrees vanishes, for instance for Cohen–Macaulay posets.

The signs of the boundary map are given by a linear extension of the order of `P`.

## References

* R. P. Stanley, *Some aspects of groups acting on finite posets*, J. Combin. Theory Ser. A 32
  (1982), 132–161.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.SetChain TopComb.Nerve

namespace TopComb

/-! ### The representation -/

section Rep

variable {P : Type*} [PartialOrder P]

/-- A group that acts on a partially ordered set acts on the same set with a linear extension of the
order. -/
instance LinearExtension.instMulAction {G : Type*} [Monoid G] {P : Type*} [MulAction G P] :
    MulAction G (LinearExtension P) :=
  inferInstanceAs (MulAction G P)

/-- The order complex of `P`, as a complex with linearly ordered vertices. -/
def linearOrderComplex (P : Type*) [PartialOrder P] :
    PreAbstractSimplicialComplex (LinearExtension P) :=
  (orderComplex P).toPreAbstractSimplicialComplex

theorem mem_linearOrderComplex_iff {s : Finset P} :
    (show Finset (LinearExtension P) from s) ∈ linearOrderComplex P ↔ s ∈ orderComplex P := Iff.rfl

variable {G : Type*} [Group G] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]

theorem image_smul_mem_linearOrderComplex (g : G) :
    ∀ s ∈ augFaces (linearOrderComplex P), s.image (g • ·) ∈ augFaces (linearOrderComplex P) := by
  rintro s (rfl | hs)
  · exact Or.inl (image_empty _)
  · let d : DecidableEq P := (inferInstance : DecidableEq (LinearExtension P))
    have h : ∀ {t : Finset P}, t ∈ orderComplex P → t.image (g • ·) ∈ orderComplex P := by
      intro t ht
      obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 ht
      refine mem_orderComplex_iff'.2 ⟨hne.image _, fun a ha b hb => ?_⟩
      obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
      exact (hch a ha' b hb').imp (fun h => smul_le_smul_of_covariant g h)
        fun h => smul_le_smul_of_covariant g h
    exact Or.inr (h hs)

/-- **The action on the homology of a poset.** A group that acts on `P` by order automorphisms acts
on the reduced homology `H̃_d(Δ(P); k)` of the order complex. -/
def posetHomologyRep (k : Type*) [CommRing k] (G : Type*) [Group G] (P : Type*) [PartialOrder P]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (d : ℕ) :
    Representation k G (RedHom k (augFaces (linearOrderComplex P)) d) :=
  redHomRep k image_smul_mem_linearOrderComplex d

omit [CovariantClass G P (· • ·) (· ≤ ·)] in
/-- The reduced Euler characteristic of the poset of the fixed points of `g`. -/
theorem reducedEulerChar_fullSub_fixed (g : G) :
    (fullSub (linearOrderComplex P) {p | g • p = p}).reducedEulerChar =
      (orderComplex {p : P // g • p = p}).reducedEulerChar := by
  classical
  have h : (orderComplex {p : P // g • p = p}).toPreAbstractSimplicialComplex.map
      (Subtype.val : _ → P) =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex {p | g • p = p} := by
    change (orderComplex ↥{p : P | g • p = p}).toPreAbstractSimplicialComplex.map
      (Subtype.val : _ → P) = _
    rw [← restrict_orderComplex]
    exact SetLike.ext fun τ => mem_map_restrict_iff _ _ τ
  have h' := reducedEulerChar_map_of_injective (κ := P)
    (K := (orderComplex {p : P // g • p = p}).toPreAbstractSimplicialComplex)
      Subtype.val_injective
  rw [h] at h'
  have hK : fullSub (linearOrderComplex P) {p | g • p = p} =
    fullSub (orderComplex P).toPreAbstractSimplicialComplex {p : P | g • p = p} := rfl
  rw [hK]
  exact h'.trans (toPreAbstractSimplicialComplex_reducedEulerChar _)

variable [Finite G]

/-- A group element that maps a chain to itself fixes its elements. -/
theorem smul_eq_of_image_eq_linearOrderComplex (g : G) :
    ∀ s ∈ linearOrderComplex P, s.image (g • ·) = s → ∀ v ∈ s, g • v = v := by
  intro s hs h
  have key : ∀ t : Finset P, t ∈ orderComplex P → (∀ v ∈ t, g • v ∈ t) → ∀ v ∈ t, g • v = v :=
    fun t ht hg => smul_eq_of_map_eq_orderComplex smul_eq_of_smul_le_of_finite g ht
      (Finset.eq_of_subset_of_card_le (Finset.map_subset_iff_subset_preimage.2 fun v hv =>
        Finset.mem_preimage.2 (hg v hv)) (Finset.card_map _).ge)
  exact key s hs fun v hv => h.subset (mem_image_of_mem (g • ·) hv)

variable [Finite P] (k : Type*) [Field k]

/-- **The alternating sum of the characters on the homology of a poset.** Let the finite group `G`
act by order automorphisms on the finite nonempty poset `P` in which every chain has at most `N`
elements. For `g ∈ G`,

`∑_{d < N} (-1) ^ d tr (g | H̃_d(Δ(P); k)) = χ̃(Δ(P^g))`,

where `P^g` is the poset of the fixed points of `g`. -/
theorem sum_character_posetHomologyRep [Nonempty P] {N : ℕ}
    (hN : ∀ s ∈ orderComplex P, s.card ≤ N) (g : G) :
    ∑ d ∈ range N, (-1 : k) ^ d * (posetHomologyRep k G P d).character g =
      ((orderComplex {p : P // g • p = p}).reducedEulerChar : k) := by
  have hne : linearOrderComplex P ≠ ⊥ := fun h => by
    obtain ⟨p⟩ := ‹Nonempty P›
    have : ({p} : Finset (LinearExtension P)) ∈ linearOrderComplex P :=
      mem_linearOrderComplex_iff.2
        (mem_orderComplex_iff'.2 ⟨singleton_nonempty p, fun a ha b hb =>
          Or.inl ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm).le⟩)
    rw [h] at this
    exact this
  have : Finite (LinearExtension P) := ‹Finite P›
  exact (sum_character_redHomRep image_smul_mem_linearOrderComplex (Set.toFinite _) hN hne g
    (smul_eq_of_image_eq_linearOrderComplex g)).trans
      (congrArg _ (reducedEulerChar_fullSub_fixed g))

/-- **The character in the top degree.** Let the finite group `G` act by order automorphisms on the
finite poset `P` in which every chain has at most `d + 1` elements, and suppose that the reduced
homology of the order complex vanishes in the degrees below `d`. For `g ∈ G`,

`tr (g | H̃_d(Δ(P); k)) = (-1) ^ d χ̃(Δ(P^g))`. -/
theorem character_posetHomologyRep {d : ℕ} (hN : ∀ s ∈ orderComplex P, s.card ≤ d + 1)
    (h : IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex (d + 1)) (g : G) :
    (posetHomologyRep k G P d).character g =
      (-1) ^ d * ((orderComplex {p : P // g • p = p}).reducedEulerChar : k) := by
  have : Finite (LinearExtension P) := ‹Finite P›
  exact (character_redHomRep_of_isAcyclicBelow image_smul_mem_linearOrderComplex (Set.toFinite _) hN
    h g (smul_eq_of_image_eq_linearOrderComplex g)).trans
      (congrArg _ (congrArg _ (reducedEulerChar_fullSub_fixed g)))

end Rep

/-! ### The Möbius function of the fixed points -/

section Moebius

variable {L : Type*} [PartialOrder L] [BoundedOrder L] {G : Type*} [Group G] [MulAction G L]
  [CovariantClass G L (· • ·) (· ≤ ·)]

theorem smul_bot_eq_bot (g : G) : g • (⊥ : L) = ⊥ :=
  le_bot_iff.1 ((smul_le_smul_of_covariant g bot_le).trans_eq (smul_inv_smul g ⊥))

theorem smul_top_eq_top (g : G) : g • (⊤ : L) = ⊤ :=
  top_le_iff.1 ((smul_inv_smul g ⊤).symm.trans_le (smul_le_smul_of_covariant g le_top))

variable (G L) in
/-- A group that acts by order automorphisms on a poset with least and greatest elements acts on its
proper part. -/
@[instance_reducible]
def properPartMulAction : MulAction G {x : L // x ≠ ⊥ ∧ x ≠ ⊤} where
  smul g x := ⟨g • x.1, fun h => x.2.1 (MulAction.injective g (h.trans (smul_bot_eq_bot g).symm)),
    fun h => x.2.2 (MulAction.injective g (h.trans (smul_top_eq_top g).symm))⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- The fixed points of an order automorphism contain the least and the greatest element. -/
@[instance_reducible]
def fixedBoundedOrder (g : G) : BoundedOrder {x : L // g • x = x} where
  bot := ⟨⊥, smul_bot_eq_bot g⟩
  bot_le _ := bot_le (α := L)
  top := ⟨⊤, smul_top_eq_top g⟩
  le_top _ := le_top (α := L)

/-- By Hall's theorem, the reduced Euler characteristic of the fixed points in the proper part of
`L` is the value `μ(0, 1)` for the poset of the fixed points in `L`. -/
theorem reducedEulerChar_fixed_eq_mu (k : Type*) [Ring k] [Nontrivial L]
    [MulAction G {x : L // x ≠ ⊥ ∧ x ≠ ⊤}]
    (hact : ∀ (g : G) (x : {x : L // x ≠ ⊥ ∧ x ≠ ⊤}), ((g • x : {x : L // x ≠ ⊥ ∧ x ≠ ⊤}) : L) =
      g • (x : L)) (g : G) [LocallyFiniteOrder {x : L // g • x = x}]
    [DecidableEq {x : L // g • x = x}] [BoundedOrder {x : L // g • x = x}] :
    ((orderComplex {p : {x : L // x ≠ ⊥ ∧ x ≠ ⊤} // g • p = p}).reducedEulerChar : k) =
      IncidenceAlgebra.mu k (⊥ : {x : L // g • x = x}) ⊤ := by
  have hb : ((⊥ : {x : L // g • x = x}) : L) = ⊥ :=
    le_bot_iff.1 (show (⊥ : {x : L // g • x = x}) ≤ ⟨⊥, smul_bot_eq_bot g⟩ from bot_le)
  have ht : ((⊤ : {x : L // g • x = x}) : L) = ⊤ :=
    top_le_iff.1 (show (⟨⊤, smul_top_eq_top g⟩ : {x : L // g • x = x}) ≤ ⊤ from le_top)
  have : Nontrivial {x : L // g • x = x} :=
    ⟨⊥, ⊤, fun h => bot_ne_top (hb.symm.trans ((congrArg Subtype.val h).trans ht))⟩
  rw [AcyclicCat.mu_bot_top_eq_reducedEulerChar]
  refine congrArg _ (AcyclicCat.reducedEulerChar_orderComplex_congr ?_)
  exact
    { toFun := fun p => ⟨⟨p.1.1, (hact g p.1).symm.trans (congrArg Subtype.val p.2)⟩,
        fun h => p.1.2.1 ((congrArg Subtype.val h).trans hb),
        fun h => p.1.2.2 ((congrArg Subtype.val h).trans ht)⟩
      invFun := fun x => ⟨⟨x.1.1, fun h => x.2.1 (Subtype.ext (h.trans hb.symm)),
        fun h => x.2.2 (Subtype.ext (h.trans ht.symm))⟩, Subtype.ext ((hact g _).trans x.1.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

variable (k : Type*) [Field k] [Finite G] [Finite L] [Nontrivial L]
  [MulAction G {x : L // x ≠ ⊥ ∧ x ≠ ⊤}]
  [CovariantClass G {x : L // x ≠ ⊥ ∧ x ≠ ⊤} (· • ·) (· ≤ ·)]

/-- **The alternating sum of the characters as a Möbius number.** Let the finite group `G` act by
order automorphisms on the finite poset `L` with least element `0` and greatest element `1`, and let
the chains of the proper part `P = L ∖ {0, 1} ≠ ∅` have at most `N` elements. For `g ∈ G`,

`∑_{d < N} (-1) ^ d tr (g | H̃_d(Δ(P); k)) = μ_{L^g}(0, 1)`. -/
theorem sum_character_posetHomologyRep_eq_mu [Nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤}] {N : ℕ}
    (hact : ∀ (g : G) (x : {x : L // x ≠ ⊥ ∧ x ≠ ⊤}), ((g • x : {x : L // x ≠ ⊥ ∧ x ≠ ⊤}) : L) =
      g • (x : L)) (hN : ∀ s ∈ orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}, s.card ≤ N) (g : G)
    [LocallyFiniteOrder {x : L // g • x = x}] [DecidableEq {x : L // g • x = x}]
    [BoundedOrder {x : L // g • x = x}] :
    ∑ d ∈ range N, (-1 : k) ^ d *
      (posetHomologyRep k G {x : L // x ≠ ⊥ ∧ x ≠ ⊤} d).character g =
        IncidenceAlgebra.mu k (⊥ : {x : L // g • x = x}) ⊤ :=
  (sum_character_posetHomologyRep k hN g).trans (reducedEulerChar_fixed_eq_mu k hact g)

/-- **The character in the top degree as a Möbius number.** If the chains of the proper part
`P = L ∖ {0, 1}` have at most `d + 1` elements and the reduced homology of `P` vanishes in the
degrees below `d`, then `tr (g | H̃_d(Δ(P); k)) = (-1) ^ d μ_{L^g}(0, 1)` for `g ∈ G`. -/
theorem character_posetHomologyRep_eq_mu {d : ℕ}
    (hact : ∀ (g : G) (x : {x : L // x ≠ ⊥ ∧ x ≠ ⊤}), ((g • x : {x : L // x ≠ ⊥ ∧ x ≠ ⊤}) : L) =
      g • (x : L)) (hN : ∀ s ∈ orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}, s.card ≤ d + 1)
    (h : IsAcyclicBelow k (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex
      (d + 1)) (g : G) [LocallyFiniteOrder {x : L // g • x = x}]
    [DecidableEq {x : L // g • x = x}] [BoundedOrder {x : L // g • x = x}] :
    (posetHomologyRep k G {x : L // x ≠ ⊥ ∧ x ≠ ⊤} d).character g =
      (-1) ^ d * IncidenceAlgebra.mu k (⊥ : {x : L // g • x = x}) ⊤ :=
  (character_posetHomologyRep k hN h g).trans
    (congrArg _ (reducedEulerChar_fixed_eq_mu k hact g))

end Moebius

end TopComb
