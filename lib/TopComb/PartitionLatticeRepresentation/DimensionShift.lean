module

public import TopComb.CohenMacaulay.TopHomology
public import TopComb.PosetHomology.GroupAction
public import Mathlib.RepresentationTheory.Basic

/-!
# Fixed vectors and norms in complexes with a free action

Let `G` be a finite cyclic group with the generator `t`, let `k` be a field, and let `G` act on a
complex with finitely many vertices such that no face except the empty face is mapped to itself by
an element `g ≠ 1`. A submodule `U` of the chains with an action of `G`
has an invariant: the dimension of the space of the fixed vectors modulo the image of the norm
`∑ g`. If the reduced homology vanishes below the degree `m`, then this dimension is the same for the cycles in the
degree `m` as for the chains `k` in degree `-1`. This is the dimension shifting for the Tate
cohomology of cyclic groups.

## Main results

* `inf_ker_le_map_norm`, `inf_ker_norm_le_map`: for a module that is relatively projective in the
  sense of D. G. Higman, the fixed vectors are the norms, and the kernel of the norm is the image of
  `t - 1`.
* `finrank_fixed_add_eq`: the dimension shift for one short exact sequence.
* `finrank_fixed_cycles`: the result for the cycles of a complex with a free action.
-/

@[expose] public section

noncomputable section

open Module Finset TopComb.SetChain TopComb.Nerve

namespace TopComb.PartitionRep

variable {k G M : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup M] [Module k M]
  (ρ : Representation k G M) {t : G}

/-! ### Relatively projective modules -/

omit [Fintype G] in
theorem sub_mem_map_of_generator (ht : ∀ g, g ∈ Submonoid.powers t) {F : Submodule k M}
    (hF : ∀ g, ∀ x ∈ F, ρ g x ∈ F) (g : G) {x : M} (hx : x ∈ F) :
    ρ g x - x ∈ F.map (ρ t - 1) := by
  obtain ⟨n, rfl⟩ := ht g
  change ρ (t ^ n) x - x ∈ _
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ρ (t ^ (n + 1)) x - x = (ρ t - 1) (ρ (t ^ n) x) + (ρ (t ^ n) x - x) := by
      rw [pow_succ', map_mul, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
      abel
    rw [h]
    exact add_mem ⟨_, hF _ x hx, rfl⟩ ih

omit [Fintype G] in
theorem apply_eq_of_generator (ht : ∀ g, g ∈ Submonoid.powers t) {x : M}
    (hx : (ρ t - 1) x = 0) (g : G) : ρ g x = x := by
  obtain ⟨n, rfl⟩ := ht g
  have hx : ρ t x = x := sub_eq_zero.1 hx
  change ρ (t ^ n) x = x
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hx, ih]

variable {ρ} {F : Submodule k M} {θ : M →ₗ[k] M}

theorem inf_ker_le_map_norm (ht : ∀ g, g ∈ Submonoid.powers t) (hθ : ∀ x ∈ F, θ x ∈ F)
    (h : ∀ x ∈ F, ∑ g, ρ g (θ (ρ g⁻¹ x)) = x) : F ⊓ LinearMap.ker (ρ t - 1) ≤ F.map ρ.norm := by
  rintro x ⟨hx, hx'⟩
  refine ⟨θ x, hθ x hx, ?_⟩
  refine Eq.trans ?_ (h x hx)
  rw [Representation.norm, LinearMap.sum_apply]
  exact sum_congr rfl fun g _ => by rw [apply_eq_of_generator ρ ht hx' g⁻¹]

theorem inf_ker_norm_le_map (ht : ∀ g, g ∈ Submonoid.powers t) (hF : ∀ g, ∀ x ∈ F, ρ g x ∈ F)
    (hθ : ∀ x ∈ F, θ x ∈ F) (h : ∀ x ∈ F, ∑ g, ρ g (θ (ρ g⁻¹ x)) = x) :
    F ⊓ LinearMap.ker ρ.norm ≤ F.map (ρ t - 1) := by
  rintro x ⟨hx, hx'⟩
  have h₁ : ∑ g, θ (ρ g⁻¹ x) = 0 := by
    have h₀ : ∑ g : G, ρ g⁻¹ x = ∑ g, ρ g x :=
      Fintype.sum_equiv (Equiv.inv G) _ (fun g => ρ g x) fun _ => rfl
    rw [← map_sum, h₀]
    have : ρ.norm x = ∑ g, ρ g x := by rw [Representation.norm, LinearMap.sum_apply]
    rw [← this, LinearMap.mem_ker.1 hx', map_zero]
  have h₂ : x = ∑ g, (ρ g (θ (ρ g⁻¹ x)) - θ (ρ g⁻¹ x)) := by
    rw [sum_sub_distrib, h₁, sub_zero, h x hx]
  rw [h₂]
  exact sum_mem fun g _ => sub_mem_map_of_generator ρ ht hF g (hθ _ (hF _ x hx))

/-! ### The dimension shift -/

/-- **The dimension shift.** Let `F` be a relatively projective module and let `b` be an equivariant
map, so that there is the exact sequence `0 → ker b ∩ F → F → b F → 0`. Then the dimensions of the
spaces of the fixed vectors modulo the norms agree for the first and for the last term. -/
theorem finrank_fixed_add_eq [FiniteDimensional k M] (ht : ∀ g, g ∈ Submonoid.powers t)
    (hF : ∀ g, ∀ x ∈ F, ρ g x ∈ F) (hθ : ∀ x ∈ F, θ x ∈ F)
    (h : ∀ x ∈ F, ∑ g, ρ g (θ (ρ g⁻¹ x)) = x) {b : M →ₗ[k] M} (hb : ∀ g x, b (ρ g x) = ρ g (b x)) :
    finrank k ↥((F ⊓ LinearMap.ker b) ⊓ LinearMap.ker (ρ t - 1)) +
        finrank k ((F.map b).map ρ.norm) =
      finrank k ((F ⊓ LinearMap.ker b).map ρ.norm) +
        finrank k ↥(F.map b ⊓ LinearMap.ker (ρ t - 1)) := by
  have hT (x) : (ρ t - 1) x = ρ t x - x := rfl
  have hN (x) : ρ.norm x = ∑ g, ρ g x := by rw [Representation.norm, LinearMap.sum_apply]
  have hbN (x) : b (ρ.norm x) = ρ.norm (b x) := by
    rw [hN, hN, map_sum]
    exact sum_congr rfl fun g _ => hb g x
  have hbT (x) : b ((ρ t - 1) x) = (ρ t - 1) (b x) := by rw [hT, hT, map_sub, hb]
  have hNF (x) (hx : x ∈ F) : ρ.norm x ∈ F := by
    rw [hN]
    exact sum_mem fun g _ => hF g x hx
  have hTF (x) (hx : x ∈ F) : (ρ t - 1) x ∈ F := sub_mem (hF t x hx) hx
  have hTN (x) : (ρ t - 1) (ρ.norm x) = 0 := by
    rw [hT, Representation.self_norm_apply, sub_self]
  have hNT (x) : ρ.norm ((ρ t - 1) x) = 0 := by
    rw [hT, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun (ρ.norm_comp_self t) x
  let P := F ⊓ LinearMap.ker (ρ.norm ∘ₗ b)
  have e₁ : P.map ρ.norm = (F ⊓ LinearMap.ker b) ⊓ LinearMap.ker (ρ t - 1) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨hNF x hx, (hbN x).trans hx'⟩, hTN x⟩
    · rintro x ⟨⟨hx, hx'⟩, hx''⟩
      obtain ⟨y, hy, rfl⟩ := inf_ker_le_map_norm ht hθ h ⟨hx, hx''⟩
      exact ⟨y, ⟨hy, (hbN y).symm.trans hx'⟩, rfl⟩
  have e₂ : P ⊓ LinearMap.ker ρ.norm = F.map (ρ t - 1) := by
    refine le_antisymm (fun x hx => inf_ker_norm_le_map ht hF hθ h ⟨hx.1.1, hx.2⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨hTF x hx, ?_⟩, hNT x⟩
    change ρ.norm (b ((ρ t - 1) x)) = 0
    rw [hbT, hNT]
  have e₃ : P.map b = F.map b ⊓ LinearMap.ker ρ.norm := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hx'⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨x, ⟨hx, hx'⟩, rfl⟩
  have e₄ : P ⊓ LinearMap.ker b = F ⊓ LinearMap.ker b := by
    refine le_antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1, ?_⟩, hx.2⟩
    change ρ.norm (b x) = 0
    rw [LinearMap.mem_ker.1 hx.2, map_zero]
  have e₅ : (F.map (ρ t - 1)).map b = (F.map b).map (ρ t - 1) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (F.map ·) (LinearMap.ext hbT)
  have e₆ : F.map (ρ t - 1) ⊓ LinearMap.ker b =
      (F ⊓ LinearMap.ker b) ⊓ LinearMap.ker ρ.norm := by
    refine le_antisymm ?_ fun x hx => ⟨inf_ker_norm_le_map ht hF hθ h ⟨hx.1.1, hx.2⟩, hx.1.2⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    exact ⟨⟨hTF x hx, hx'⟩, hNT x⟩
  have h₁ := finrank_map_add_finrank_inf_ker P ρ.norm
  have h₂ := finrank_map_add_finrank_inf_ker P b
  have h₃ := finrank_map_add_finrank_inf_ker (F ⊓ LinearMap.ker b) ρ.norm
  have h₄ := finrank_map_add_finrank_inf_ker (F.map (ρ t - 1)) b
  have h₅ := finrank_map_add_finrank_inf_ker (F.map b) (ρ t - 1)
  have h₆ := finrank_map_add_finrank_inf_ker (F.map b) ρ.norm
  rw [e₁, e₂] at h₁
  rw [e₃, e₄] at h₂
  rw [e₅, e₆] at h₄
  omega

/-! ### Complexes with a free action -/

variable {ι : Type*} [LinearOrder ι] [MulAction G ι]

variable (k G ι) in
/-- The action of a group on the chains. -/
def chainRep : Representation k G (Finset ι →₀ k) where
  toFun g := chainMap k (g • · : ι → ι)
  map_one' := LinearMap.ext fun c => by
    have h : ((1 : G) • · : ι → ι) = id := funext fun v => one_smul G v
    rw [h, chainMap_id]
    rfl
  map_mul' g g' := LinearMap.ext fun c => by
    have h : ((g * g') • · : ι → ι) = (g • ·) ∘ (g' • ·) := funext fun v => mul_smul g g' v
    rw [h, mul_apply_eq_comp, chainMap_comp]

variable {S : Set (Finset ι)}

omit [Fintype G] in
/-- An element of the group maps a face to plus or minus its image. -/
theorem exists_chainRep_single (g : G) (s : Finset ι) :
    ∃ ε : k, chainRep k G ι g (Finsupp.single s 1) = Finsupp.single (s.image (g • ·)) ε := by
  have h := chainMap_single_mem_supported k (MulAction.injective (β := ι) g)
    (T := {s.image (g • ·)}) (Set.mem_singleton _) rfl (1 : k)
  refine ⟨chainMap k (g • · : ι → ι) (Finsupp.single s 1) (s.image (g • ·)), ?_⟩
  refine Finsupp.ext fun u => ?_
  change chainMap k (g • · : ι → ι) (Finsupp.single s 1) u = _
  by_cases hu : u = s.image (g • ·)
  · rw [hu, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hu]
    by_contra hne
    exact hu (h (Finsupp.mem_support_iff.2 hne)).1

omit [Fintype G] in
theorem image_image_smul (g g' : G) (s : Finset ι) :
    (s.image (g' • ·)).image (g • ·) = s.image ((g * g') • ·) := by
  rw [image_image]
  exact image_congr fun v _ => (mul_smul g g' v).symm

/-- **Chains of a free action.** If no face in `S` with `n` vertices is mapped to itself by an
element `g ≠ 1`, then the chains on these faces are relatively projective. -/
theorem exists_sum_conj_eq {n : ℕ}
    (hfree : ∀ g : G, ∀ s ∈ faces S n, s.image (g • ·) = s → g = 1) :
    ∃ θ : (Finset ι →₀ k) →ₗ[k] (Finset ι →₀ k),
      (∀ x ∈ Finsupp.supported k k (faces S n), θ x ∈ Finsupp.supported k k (faces S n)) ∧
      ∀ x ∈ Finsupp.supported k k (faces S n),
        ∑ g, chainRep k G ι g (θ (chainRep k G ι g⁻¹ x)) = x := by
  classical
  let r : Setoid (Finset ι) :=
    { r := fun s s' => ∃ g : G, s.image (g • ·) = s'
      iseqv := ⟨fun s => ⟨1, by simp⟩, fun {s s'} ⟨g, hg⟩ => ⟨g⁻¹, by
          rw [← hg, image_image_smul, inv_mul_cancel]
          simp⟩,
        fun {s s' s''} ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, by rw [← hg', ← hg, image_image_smul]⟩⟩ }
  let A : Set (Finset ι) := {s | (Quotient.mk r s).out = s}
  let θ : (Finset ι →₀ k) →ₗ[k] (Finset ι →₀ k) :=
    Finsupp.linearCombination k fun s => if s ∈ A then Finsupp.single s 1 else 0
  have hθ (s) (c : k) : θ (Finsupp.single s c) = if s ∈ A then Finsupp.single s c else 0 := by
    rw [Finsupp.linearCombination_single]
    split_ifs
    · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [smul_zero]
  have key (s) (hs : s ∈ faces S n) :
      ∑ g, chainRep k G ι g (θ (chainRep k G ι g⁻¹ (Finsupp.single s 1))) =
        Finsupp.single s 1 := by
    have hout : r (Quotient.mk r s).out s := Quotient.mk_out (s := r) s
    obtain ⟨g₀, hg₀⟩ := hout
    have h₁ : s.image (g₀⁻¹ • ·) = (Quotient.mk r s).out := by
      refine (congrArg (image (g₀⁻¹ • ·)) hg₀.symm).trans ?_
      rw [image_image_smul, inv_mul_cancel]
      simp
    have hA (g : G) : s.image (g⁻¹ • ·) ∈ A ↔ g = g₀ := by
      have h₂ : Quotient.mk r (s.image (g⁻¹ • ·)) = Quotient.mk r s :=
        (Quotient.sound (s := r) ⟨g⁻¹, rfl⟩).symm
      constructor
      · intro h
        have h₃ : (Quotient.mk r s).out = s.image (g⁻¹ • ·) := h₂ ▸ h
        have h₄ : s.image ((g * g₀⁻¹) • ·) = s := by
          rw [← image_image_smul, h₁, h₃, image_image_smul, mul_inv_cancel]
          simp
        exact mul_inv_eq_one.1 (hfree _ s hs h₄)
      · rintro rfl
        change (Quotient.mk r (s.image (g⁻¹ • ·))).out = _
        rw [h₂, h₁]
    rw [sum_eq_single g₀]
    · obtain ⟨ε, hε⟩ := exists_chainRep_single (k := k) g₀⁻¹ s
      rw [hε, hθ, ite_eq_left ((hA g₀).2 rfl), ← hε, ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel, map_one, one_apply_eq_self]
    · intro g _ hg
      obtain ⟨ε, hε⟩ := exists_chainRep_single (k := k) g⁻¹ s
      rw [hε, hθ, ite_eq_right (mt (hA g).1 hg), map_zero]
    · exact fun h => absurd (mem_univ _) h
  refine ⟨θ, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine sum_mem fun s hs => ?_
    rw [hθ]
    split_ifs
    · exact Finsupp.single_mem_supported k _ (hx hs)
    · exact zero_mem _
  · let Θ : (Finset ι →₀ k) →ₗ[k] (Finset ι →₀ k) :=
      ∑ g, chainRep k G ι g ∘ₗ θ ∘ₗ chainRep k G ι g⁻¹
    have hΘ (x) : Θ x = ∑ g, chainRep k G ι g (θ (chainRep k G ι g⁻¹ x)) := by
      rw [LinearMap.sum_apply]
      rfl
    rw [← hΘ]
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum]
    refine sum_congr rfl fun s hs => ?_
    rw [← mul_one (x s), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, hΘ, key s (hx hs)]

/-- **Fixed vectors and norms in the cycles.** Let the cyclic group `G` act on a complex `S` with
finitely many vertices such that no nonempty face is mapped to itself by an element `g ≠ 1`, and let
the order of `G` be zero in the field `k`. If the reduced homology of `S` vanishes below the degree
`m`, then the space of the fixed vectors in the reduced cycles in degree `m` has one dimension more
than the space of the norms. -/
theorem finrank_fixed_cycles [Finite ι] (ht : ∀ g, g ∈ Submonoid.powers t)
    (hG : (Fintype.card G : k) = 0) (hS : ∀ (g : G), ∀ s ∈ S, s.image (g • ·) ∈ S)
    (hdown : ∀ s ∈ S, ∀ u ⊆ s, u ∈ S) (hempty : ∅ ∈ S)
    (hfree : ∀ g : G, ∀ s ∈ S, s.Nonempty → s.image (g • ·) = s → g = 1) {m : ℕ}
    (hac : ∀ j < m + 1, Acyc k S j) :
    finrank k ↥(cycles k S m ⊓ LinearMap.ker (chainRep k G ι t - 1)) =
      finrank k ((cycles k S m).map (chainRep k G ι).norm) + 1 := by
  have := Fintype.ofFinite ι
  let C (n : ℕ) : Submodule k (Finset ι →₀ k) := Finsupp.supported k k (faces S n)
  suffices h : ∀ n ≤ m + 1, finrank k ↥((C n ⊓ LinearMap.ker (bd k)) ⊓
      LinearMap.ker (chainRep k G ι t - 1)) =
        finrank k ((C n ⊓ LinearMap.ker (bd k)).map (chainRep k G ι).norm) + 1 from h _ le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    have hC : C 0 = k ∙ (Finsupp.single ∅ 1 : Finset ι →₀ k) := by
      have : faces S 0 = {∅} := Set.ext fun s =>
        ⟨fun h => card_eq_zero.1 h.2, fun h => (Set.mem_singleton_iff.1 h) ▸ ⟨hempty, rfl⟩⟩
      change Finsupp.supported k k (faces S 0) = _
      rw [this, Finsupp.supported_eq_span_single, Set.image_singleton]
    have hg (g : G) (x) (hx : x ∈ C 0) : chainRep k G ι g x = x := by
      rw [hC] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul]
      congr 1
      change chainMap k _ _ = _
      rw [chainMap_single]
      simp
    have h₁ : C 0 ⊓ LinearMap.ker (bd k) = C 0 := inf_eq_left.2 fun x hx => by
      rw [hC] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearMap.mem_ker, map_smul, bd_single]
      simp [bdFace]
    have h₂ : C 0 ⊓ LinearMap.ker (chainRep k G ι t - 1) = C 0 :=
      inf_eq_left.2 fun x hx => sub_eq_zero.2 (hg t x hx)
    have h₃ : (C 0).map (chainRep k G ι).norm = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [Representation.norm, LinearMap.sum_apply, sum_congr rfl fun g _ => hg g x hx, sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul k, hG, zero_smul]
    rw [h₁, h₂, h₃, finrank_bot, hC, finrank_span_singleton (by simp)]
  | succ n ih =>
    intro hn
    obtain ⟨θ, hθ, h⟩ := exists_sum_conj_eq (k := k) (n := n + 1) fun g s hs =>
      hfree g s hs.1 (card_pos.1 (by rw [hs.2]; exact n.succ_pos))
    have hF (g : G) (x) (hx : x ∈ C (n + 1)) : chainRep k G ι g x ∈ C (n + 1) :=
      supp_chainMap k (MulAction.injective g) (hS g) hx
    have hstep := finrank_fixed_add_eq (F := C (n + 1)) ht hF hθ h (b := bd k)
      fun g x => bd_chainMap k (MulAction.injective g) x
    have hbd : (C (n + 1)).map (bd k) = C n ⊓ LinearMap.ker (bd k) := by
      refine le_antisymm ?_ fun x hx => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨supp_bd k hdown hx, bd_bd k x⟩
      · obtain ⟨y, hy, hy'⟩ := hac n (Nat.lt_of_succ_le hn) x hx.1 hx.2
        exact ⟨y, hy, hy'⟩
    rw [hbd] at hstep
    have := ih (Nat.le_of_succ_le hn)
    omega

end TopComb.PartitionRep
