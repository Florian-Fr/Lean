module

public import TopComb.Cech.BorelFormulaElementary.TwoFactors
public import TopComb.Cech.IntegralSpheres
public import TopComb.TransformationGroups.ToralFixedSets

@[expose] public section

/-!
# Borel's formula for elementary abelian `p`-groups: mod `p` disks

Let `G` be a finite commutative group with `gᵖ = 1` for all `g`, that is `G ≅ (ℤ_p)ᵏ`, acting on a
paracompact Hausdorff finitistic space `X` with a closed invariant subset `A` such that `(X, A)` is
a mod `p` Čech cohomology `n`-disk. For a subgroup `H` let `r(H)` be the integer for which
`(X^H, A ∩ X^H)` is an `r(H)`-disk. Then `n − r(G) = ∑_H (r(H) − r(G))`, the sum over the subgroups
`H` of index `p` (`Cech.borel_formula_disk`); this is the form for disks of the remark after Theorem
III.10.12 of Bredon, *Introduction to Compact Transformation Groups*, p. 165.

**Proof.** For subgroups `L ⊂ K₀ ⊂ M` with successive indices `p` the formula
`r(L) − r(K₀) = ∑_K (r(K) − r(M))`, over the subgroups `L ⊂ K ⊂ M` of index `p` in `M` other than
`K₀`, is `CechBorel.sub_eq_sum_of_factors` for the action of a product of two groups of order `p` on
`X^L` (`Cech.disk_lattice_step`). The general case follows by induction in the modular lattice of
the subgroups (`Cech.sub_eq_sum_covBy`).
-/

noncomputable section

open Function MulAction TopComb.Smith
open scoped Pointwise

namespace TopComb.Cech

universe u

open scoped Classical in
/-- **Summation in a finite modular lattice**: if
`f(L) − f(K₀) = ∑ (f(K) − f(M))`, over the `K ≠ K₀` with `L ⋖ K ⋖ M`, whenever `L ⋖ K₀ ⋖ M`, then
`f(⊥) − f(M) = ∑_{K ⋖ M} (f(K) − f(M))`. -/
theorem sub_eq_sum_covBy {α : Type*} [Lattice α] [IsModularLattice α] [Fintype α] [OrderBot α]
    (f : α → ℤ) (h : ∀ L K₀ M : α, L ⋖ K₀ → K₀ ⋖ M → f L - f K₀ =
      ∑ K ∈ Finset.univ.filter (fun K => L ⋖ K ∧ K ⋖ M ∧ K ≠ K₀), (f K - f M)) (M : α) :
    f ⊥ - f M = ∑ K ∈ Finset.univ.filter (· ⋖ M), (f K - f M) := by
  induction M using WellFoundedLT.induction with
  | ind M ih =>
    rcases eq_or_ne M ⊥ with rfl | hM
    · rw [sub_self, Finset.sum_eq_zero fun K hK => absurd (Finset.mem_filter.1 hK).2.lt not_lt_bot]
    obtain ⟨K₀, -, hK₀⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hM)
    have h₁ : f ⊥ - f K₀ = ∑ K ∈ Finset.univ.filter (fun K => K ⋖ M ∧ K ≠ K₀), (f K - f M) := by
      rw [ih K₀ hK₀.lt, Finset.sum_congr rfl fun L hL => h L K₀ M (Finset.mem_filter.1 hL).2 hK₀,
        Finset.sum_comm' (t' := Finset.univ.filter (fun K => K ⋖ M ∧ K ≠ K₀))
          (s' := fun K => {K ⊓ K₀}) fun L K => ?_]
      · exact Finset.sum_congr rfl fun K _ => Finset.sum_singleton _ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        refine ⟨?_, h₃, h₄⟩
        rcases h₁.eq_or_eq (le_inf h₂.le h₁.le) inf_le_right with h | h
        · exact h.symm
        · rcases h₂.eq_or_eq h₁.le (inf_eq_right.1 h) with h | h
          exacts [absurd h h₁.lt.ne', absurd h.symm h₄]
      · rintro ⟨rfl, h₃, h₄⟩
        have hs : K ⊔ K₀ = M := by
          rcases h₃.eq_or_eq le_sup_left (sup_le h₃.le hK₀.le) with h | h
          · rcases hK₀.eq_or_eq (sup_eq_left.1 h) h₃.le with h' | h'
            exacts [absurd h' h₄, absurd h' h₃.lt.ne]
          · exact h
        exact ⟨inf_covBy_of_covBy_sup_left (hs ▸ h₃), inf_covBy_of_covBy_sup_right (hs ▸ hK₀),
          h₃, h₄⟩
    have h₂ : Finset.univ.filter (· ⋖ M) =
        insert K₀ (Finset.univ.filter (fun K => K ⋖ M ∧ K ≠ K₀)) := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => or_iff_not_imp_left.2 fun hne => ⟨h, hne⟩,
        fun h => h.elim (fun h => h ▸ hK₀) And.left⟩
    rw [h₂, Finset.sum_insert (by simp), ← h₁]
    ring

section Subgroups

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G]

/-- An element outside `L` in a subgroup covering `L` generates it over `L`. -/
theorem sup_zpowers_eq_of_covBy {L K : Subgroup G} (h : L ⋖ K) {c : G} (hc : c ∈ K) (hc' : c ∉ L) :
    L ⊔ Subgroup.zpowers c = K :=
  (h.eq_or_eq le_sup_left (sup_le h.le (Subgroup.zpowers_le.2 hc))).resolve_left fun e =>
    hc' (e ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers c))

variable (hexp : ∀ g : G, g ^ p = 1)

include hexp in
theorem card_zpowers_of_notMem {L : Subgroup G} {c : G} (hc : c ∉ L) :
    Nat.card (Subgroup.zpowers c) = p := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (hexp c) fun h => hc (h ▸ L.one_mem)

include hexp in
/-- **The subgroups of index `p`** of an elementary abelian `p`-group are the maximal ones. -/
theorem covBy_top_iff_index_eq (H : Subgroup G) : H ⋖ ⊤ ↔ H.index = p := by
  constructor
  · intro h
    obtain ⟨d, -, hd⟩ := IsConcreteLE.exists_of_lt h.lt
    have hs := sup_zpowers_eq_of_covBy h (Subgroup.mem_top d) hd
    have h₁ : H.index ∣ p := by
      rw [← Subgroup.relIndex_top_right, ← hs, sup_comm, Subgroup.relIndex_sup_right,
        ← card_zpowers_of_notMem hexp hd]
      exact Subgroup.relIndex_dvd_card _ _
    exact ((Nat.dvd_prime Fact.out).1 h₁).resolve_left fun h₂ =>
      h.lt.ne (Subgroup.index_eq_one.1 h₂)
  · intro h
    refine ⟨lt_top_iff_ne_top.2 fun h₁ => ?_, fun K h₁ h₂ => ?_⟩
    · rw [h₁, Subgroup.index_top] at h
      exact (Fact.out : p.Prime).one_lt.ne h
    · have h₃ := Subgroup.relIndex_mul_index h₁.le
      rw [h] at h₃
      rcases (Nat.dvd_prime Fact.out).1 (Dvd.intro_left _ h₃) with h₄ | h₄
      · exact h₂.ne (Subgroup.index_eq_one.1 h₄)
      · rw [h₄] at h₃
        exact h₁.not_ge (Subgroup.relIndex_eq_one.1
          (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (h₃.trans (one_mul p).symm)))

/-- Two different maximal subgroups of `M` generate `M`. -/
theorem sup_eq_of_covBy {K K' M : Subgroup G} (h : K ⋖ M) (h' : K' ⋖ M) (hne : K ≠ K') :
    K ⊔ K' = M :=
  (h.eq_or_eq le_sup_left (sup_le h.le h'.le)).resolve_left fun e =>
    (h'.eq_or_eq (sup_eq_left.1 e) h.le).elim hne h.lt.ne

/-- **The points of `X^L` whose `K₀`-orbit is invariant under `M`**, for `L ⋖ K₀ ⋖ M`: such a point
`x` is fixed by `K₀` or by some `K ≠ K₀` with `L ⋖ K ⋖ M`, namely by `G_x ∩ M`. -/
theorem forall_exists_smul_iff_exists_covBy {X : Type*} [MulAction G X] {L K₀ M : Subgroup G}
    (h₁ : L ⋖ K₀) (h₂ : K₀ ⋖ M) {c d : G} (hc : L ⊔ Subgroup.zpowers c = K₀)
    (hd : K₀ ⊔ Subgroup.zpowers d = M) {x : X} (hL : L ≤ stabilizer G x)
    (hK₀ : ¬ K₀ ≤ stabilizer G x) :
    (∀ g ∈ Subgroup.zpowers d, ∃ c' ∈ Subgroup.zpowers c, c' • x = g • x) ↔
      ∃ K : Subgroup G, (L ⋖ K ∧ K ⋖ M ∧ K ≠ K₀) ∧ K ≤ stabilizer G x := by
  constructor
  · intro h
    have hS : (stabilizer G x ⊓ M) ⊔ K₀ = M := by
      refine le_antisymm (sup_le inf_le_right h₂.le) (hd.symm.le.trans ?_)
      refine sup_le le_sup_right (Subgroup.zpowers_le.2 ?_)
      obtain ⟨c', hc', e⟩ := h d (Subgroup.mem_zpowers d)
      have hcK : c' ∈ K₀ := hc ▸ Subgroup.mem_sup_right hc'
      have h₃ : c'⁻¹ * d ∈ stabilizer G x ⊓ M := by
        refine ⟨mem_stabilizer_iff.2 ?_, M.mul_mem (M.inv_mem (h₂.le hcK))
          (hd ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers d))⟩
        rw [mul_smul, ← e, inv_smul_smul]
      have h₄ := Subgroup.mul_mem_sup h₃ hcK
      rwa [mul_comm, mul_inv_cancel_left] at h₄
    have hi : (stabilizer G x ⊓ M) ⊓ K₀ = L :=
      (h₁.eq_or_eq (le_inf (le_inf hL (h₁.le.trans h₂.le)) h₁.le) inf_le_right).resolve_right
        fun e => hK₀ ((inf_eq_right.1 e).trans inf_le_left)
    have h₃ := inf_covBy_of_covBy_sup_right (a := stabilizer G x ⊓ M) (b := K₀) (by rwa [hS])
    have h₄ := covBy_sup_of_inf_covBy_right (a := stabilizer G x ⊓ M) (b := K₀) (by rwa [hi])
    rw [hi] at h₃
    rw [hS] at h₄
    exact ⟨_, ⟨h₃, h₄, fun e => hK₀ (e.symm.le.trans inf_le_left)⟩, inf_le_left⟩
  · rintro ⟨K, ⟨-, h₃, h₄⟩, hK⟩ g hg
    have hg' : g ∈ (K ⊔ L) ⊔ Subgroup.zpowers c := by
      rw [sup_assoc, hc, sup_eq_of_covBy h₃ h₂ h₄, ← hd]
      exact Subgroup.mem_sup_right hg
    obtain ⟨k, hk, c', hc', e⟩ := Subgroup.mem_sup.1 hg'
    have hk' : k • x = x := sup_le hK hL hk
    exact ⟨c', hc', by rw [← e, mul_comm, mul_smul, hk']⟩

end Subgroups

section Disks

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Finite G] {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (hX : Finitistic X) {A : Set X} (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)

omit [Finite G] [T2Space X] [ParacompactSpace X] in
theorem isClosed_fixedPoints_sub [T2Space X] (H : Subgroup G) : IsClosed (fixedPoints H X) :=
  TauCeti.isClosed_fixedPoints_of_continuousConstSMul

omit [Finite G] [T2Space X] [ParacompactSpace X] in
theorem continuousConstSMul_fixedPoints_sub (H : Subgroup G) :
    ContinuousConstSMul G (fixedPoints H X) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

variable (hexp : ∀ g : G, g ^ p = 1) {f : Subgroup G → ℕ}
  (hf : ∀ H : Subgroup G, IsModCohomologyDisk p (fixedPoints H X) (Subtype.val ⁻¹' A) (f H))

include hexp hX hA hA' hf in
/-- **The dimensions decrease**: `r(K) ≤ r(L)` for `L ≤ K`, and `r(L) − r(K)` is even for `p`
odd. -/
theorem disk_antitone {L K : Subgroup G} (h : L ≤ K) :
    f K ≤ f L ∧ (p ≠ 2 → Even (f L - f K)) := by
  have hcl := isClosed_fixedPoints_sub (X := X) L
  have := continuousConstSMul_fixedPoints_sub (X := X) L
  have : ContinuousConstSMul K (fixedPoints L X) := ⟨fun k => continuous_const_smul (k : G)⟩
  have : ParacompactSpace (fixedPoints L X) := hcl.isClosedEmbedding_subtypeVal.paracompactSpace
  have hsub : fixedPoints K X ⊆ fixedPoints L X := fixedPoints_subgroup_antitone h
  have hfix : fixedPoints K (fixedPoints L X) = Subtype.val ⁻¹' fixedPoints K X :=
    Set.ext fun x => forall_congr' fun k => Subtype.ext_iff
  obtain ⟨r, hr, hd, he⟩ := fixed_isModCohomologyDisk (p := p) (G := K)
    (IsPGroup.of_exponent_dvd_pow (n := 1) (Monoid.exponent_dvd_of_forall_pow_eq_one fun k =>
      Subtype.ext ((congrArg _ (pow_one p)).trans (hexp k)))) (hX.subtype_of_isClosed hcl)
    (hA.preimage continuous_subtype_val) (by
      rintro k _ ⟨x, hx, rfl⟩
      exact hA' k ⟨x.1, hx, rfl⟩) (hf L)
  have e : r = f K := IsModCohomologyDisk.eq hd ((hf K).of_homeomorph
    ((Homeomorph.setCongr hfix).trans (preimageValHomeomorphOfSubset hsub)).symm rfl)
  exact e ▸ ⟨hr, he⟩

open scoped Classical in
omit [Finite G] in
include hexp hX hA hA' hf in
/-- **Borel's formula for three subgroups** `L ⋖ K₀ ⋖ M`: `r(L) − r(K₀) = ∑_K (r(K) − r(M))`, over
the subgroups `K ≠ K₀` with `L ⋖ K ⋖ M`. -/
theorem disk_lattice_step [Fintype (Subgroup G)] {L K₀ M : Subgroup G} (h₁ : L ⋖ K₀)
    (h₂ : K₀ ⋖ M) : f L - f K₀ =
      ∑ K ∈ Finset.univ.filter (fun K => L ⋖ K ∧ K ⋖ M ∧ K ≠ K₀), (f K - f M) := by
  obtain ⟨c, hcK, hcL⟩ := IsConcreteLE.exists_of_lt h₁.lt
  obtain ⟨d, hdM, hdK⟩ := IsConcreteLE.exists_of_lt h₂.lt
  have hc := sup_zpowers_eq_of_covBy h₁ hcK hcL
  have hd := sup_zpowers_eq_of_covBy h₂ hdM hdK
  let C := Subgroup.zpowers c
  let D := Subgroup.zpowers d
  have hcl := isClosed_fixedPoints_sub (X := X) L
  have := continuousConstSMul_fixedPoints_sub (X := X) L
  have : ParacompactSpace (fixedPoints L X) := hcl.isClosedEmbedding_subtypeVal.paracompactSpace
  let φ : C × D →* G := MonoidHom.coprod C.subtype D.subtype
  let _ : MulAction (C × D) (fixedPoints L X) := MulAction.compHom _ φ
  have : ContinuousConstSMul (C × D) (fixedPoints L X) := ⟨fun g => continuous_const_smul (φ g)⟩
  have hXC : ∀ (c : C) (x : fixedPoints L X), c • x = ((c, 1) : C × D) • x := fun c x =>
    congrArg (· • x) (mul_one (c : G)).symm
  have hXD : ∀ (d : D) (x : fixedPoints L X), ((1, d) : C × D) • x = (d : G) • x := fun d x =>
    congrArg (· • x) (one_mul (d : G))
  -- the fixed sets on `X^L`
  have hfC : ∀ x : fixedPoints L X, x ∈ fixedPoints C (fixedPoints L X) ↔
      x.1 ∈ fixedPoints K₀ X := fun x => by
    rw [mem_fixedPoints_subgroup_iff (K := K₀), ← hc, sup_le_iff]
    exact ⟨fun h => ⟨mem_fixedPoints_subgroup_iff.1 x.2, fun g hg => congrArg Subtype.val
      (h ⟨g, hg⟩)⟩, fun h g => Subtype.ext (h.2 g.2)⟩
  have hfE : ∀ x : fixedPoints L X, x ∈ fixedPoints (C × D) (fixedPoints L X) ↔
      x.1 ∈ fixedPoints M X := fun x => by
    rw [mem_fixedPoints_subgroup_iff (K := M), ← hd, sup_le_iff,
      ← mem_fixedPoints_subgroup_iff, ← hfC]
    refine ⟨fun h => ⟨fun g => (hXC g x).trans (h _), fun g hg => congrArg Subtype.val
      ((hXD ⟨g, hg⟩ x).symm.trans (h (1, ⟨g, hg⟩)))⟩, fun h g => ?_⟩
    have h₃ : (g.2 : G) • x = x := Subtype.ext (h.2 g.2.2)
    have h₄ : (g.1 : G) • x = x := h.1 g.1
    exact (mul_smul (g.1 : G) (g.2 : G) x).trans ((congrArg _ h₃).trans h₄)
  have hdisk : ∀ {S : Set (fixedPoints L X)} (H : Subgroup G), L ≤ H →
      (∀ x, x ∈ S ↔ x.1 ∈ fixedPoints H X) → IsModCohomologyDisk p S
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) (f H) := fun {S} H hH hS => by
    obtain rfl : S = Subtype.val ⁻¹' fixedPoints H X := Set.ext hS
    exact (hf H).of_homeomorph (preimageValHomeomorphOfSubset
      (fixedPoints_subgroup_antitone hH)).symm rfl
  have hjoin : ∀ {K K' : Subgroup G} {x : X}, K ⋖ M → K' ⋖ M → K ≠ K' → x ∈ fixedPoints K X →
      x ∈ fixedPoints K' X → x ∈ fixedPoints M X := fun h h' hne hx hx' => by
    rw [mem_fixedPoints_subgroup_iff] at hx hx' ⊢
    exact (sup_eq_of_covBy h h' hne).symm.le.trans (sup_le hx hx')
  refine CechBorel.sub_eq_sum_of_factors (C := C) (D := D) hXC (card_zpowers_of_notMem hexp hcL)
    (card_zpowers_of_notMem hexp hdK) (hX.subtype_of_isClosed hcl)
    (hA.preimage continuous_subtype_val) ?_ (hf L) (hdisk K₀ h₁.le hfC)
    (hdisk M (h₁.le.trans h₂.le) hfE) _ (fun K : Subgroup G =>
      Subtype.val ⁻¹' MulAction.fixedPoints K X) f
    (fun K _ => (isClosed_fixedPoints_sub K).preimage continuous_subtype_val) ?_ ?_ ?_ ?_ ?_
  · rintro g _ ⟨x, hx, rfl⟩
    exact hA' (φ g) ⟨x.1, hx, rfl⟩
  · exact fun K _ c x hx => ((c : G) • (⟨x.1, hx⟩ : fixedPoints K X)).2
  · intro K hK
    obtain ⟨-, h₃, h₄⟩ := (Finset.mem_filter.1 hK).2
    ext x
    rw [hfE]
    exact ⟨fun h => hjoin h₃ h₂ h₄ h.1 ((hfC x).1 h.2), fun h =>
      ⟨fixedPoints_subgroup_antitone h₃.le h, (hfC x).2 (fixedPoints_subgroup_antitone h₂.le h)⟩⟩
  · exact fun K hK => hdisk K (Finset.mem_filter.1 hK).2.1.le fun x => Iff.rfl
  · exact fun K hK K' hK' hne x hx => (hfE x).2 (hjoin (Finset.mem_filter.1 hK).2.2.1
      (Finset.mem_filter.1 hK').2.2.1 hne hx.1 hx.2)
  · intro x hxC
    rw [hfC, mem_fixedPoints_subgroup_iff] at hxC
    refine Iff.trans ?_ ((forall_exists_smul_iff_exists_covBy h₁ h₂ hc hd
      (mem_fixedPoints_subgroup_iff.1 x.2) hxC).trans ?_)
    · refine ⟨fun h g hg => ?_, fun h g => ?_⟩
      · obtain ⟨c', hc'⟩ := h ⟨g, hg⟩
        exact ⟨c', c'.2, congrArg Subtype.val (hc'.trans (hXD _ x))⟩
      · obtain ⟨c', hc', e⟩ := h g g.2
        exact ⟨⟨c', hc'⟩, (Subtype.ext e : (c' : G) • x = (g : G) • x).trans (hXD _ x).symm⟩
    · exact exists_congr fun K => and_congr (by simp) mem_fixedPoints_subgroup_iff.symm

include hexp hX hA hA' hf in
/-- **Borel's formula for elementary abelian `p`-groups, for disks** (the remark after Theorem
III.10.12 of Bredon, *Introduction to Compact Transformation Groups*, p. 165): let `G ≅ (ℤ_p)ᵏ` act
on a paracompact Hausdorff finitistic space `X`, let `A` be closed and invariant, and let
`(X^H, A ∩ X^H)` be a mod `p` Čech cohomology `r(H)`-disk for all subgroups `H`. Then
`r(1) − r(G) = ∑_H (r(H) − r(G))`, the sum over the subgroups `H` of index `p`. -/
theorem borel_formula_disk (𝓗 : Finset (Subgroup G)) (h𝓗 : ∀ H, H ∈ 𝓗 ↔ H.index = p) :
    (f ⊥ : ℤ) - f ⊤ = ∑ H ∈ 𝓗, ((f H : ℤ) - f ⊤) := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  have hle : ∀ {L K : Subgroup G}, L ≤ K → f K ≤ f L := fun h =>
    (disk_antitone hX hA hA' hexp hf h).1
  rw [sub_eq_sum_covBy (fun H => (f H : ℤ)) (fun L K₀ M h₁ h₂ => ?_) ⊤]
  · refine Finset.sum_congr (Finset.ext fun H => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, h𝓗, covBy_top_iff_index_eq hexp]
    exact and_iff_right (Finset.mem_univ _)
  · rw [← Nat.cast_sub (hle h₁.le), disk_lattice_step hX hA hA' hexp hf h₁ h₂, Nat.cast_sum]
    exact Finset.sum_congr rfl fun K hK => Nat.cast_sub (hle (Finset.mem_filter.1 hK).2.2.1.le)

end Disks

end TopComb.Cech
