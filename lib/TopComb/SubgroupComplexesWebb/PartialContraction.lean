module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Basic

/-!
# Equivariant contractions of complexes of permutation modules

Let `k` be a commutative ring and let `⋯ → k[X₂] → k[X₁] → k[X₀]` be a complex of free modules on
sets `Xₙ` with an action of a group `G`, with equivariant boundary maps, such that the stabilizer of
`x ∈ Xₙ₊₁` fixes the elements of `Xₙ` that occur in the boundary of `x`. The augmented chain complex
of the order complex of a poset with an action of `G` has these properties.

* `TopComb.SubgroupComplexes.exists_partial_contraction`: suppose that for all nontrivial
  stabilizers `H` the complex of the elements fixed by `H` is acyclic. Then there is an equivariant
  map `s` of degree one such that `d s + s d` is the identity on all `x` with nontrivial stabilizer.
* `TopComb.SubgroupComplexes.exists_contraction_modulo_trace`: let `Q` be a finite subgroup of `G`
  of finite index such that the index is a unit of `k`, and suppose that the assumption holds for
  the subgroups of `Q`. Then there is a `G`-equivariant map `s` of degree one such that
  `1 - d s - s d` is in every degree of the form `∑ g, g θ g⁻¹` with a `k`-linear map `θ`. Such maps
  factor through projective modules over the group algebra.

## References

* P. J. Webb, *A split exact sequence of Mackey functors*, Comment. Math. Helv. 66 (1991), 34–69.
-/

@[expose] public section

open MulAction

namespace TopComb.SubgroupComplexes

/-! ### Permutation modules -/

section PermRep

variable (k : Type*) [CommRing k] (G : Type*) [Group G] (X : Type*) [MulAction G X]

/-- The permutation representation of `G` on the finitely supported functions on a `G`-set. -/
noncomputable def permRep : Representation k G (X →₀ k) where
  toFun g := Finsupp.lmapDomain k k (g • ·)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul]

variable {k G X}

@[simp] theorem permRep_single (g : G) (x : X) (a : k) :
    permRep k G X g (Finsupp.single x a) = Finsupp.single (g • x) a :=
  Finsupp.mapDomain_single

theorem permRep_inv_apply (g : G) (c : X →₀ k) :
    permRep k G X g⁻¹ (permRep k G X g c) = c := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem permRep_apply_inv (g : G) (c : X →₀ k) :
    permRep k G X g (permRep k G X g⁻¹ c) = c := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

variable (k X) in
/-- The chains on the elements that are fixed by the subgroup `H`. -/
def fixedChains (H : Subgroup G) : Submodule k (X →₀ k) :=
  Finsupp.supported k k {x | H ≤ stabilizer G x}

theorem fixedChains_anti {H K : Subgroup G} (h : H ≤ K) : fixedChains k X K ≤ fixedChains k X H :=
  Finsupp.supported_mono fun _ hx => h.trans hx

theorem single_mem_fixedChains {H : Subgroup G} {x : X} (h : H ≤ stabilizer G x) (a : k) :
    Finsupp.single x a ∈ fixedChains k X H := Finsupp.single_mem_supported k a h

/-- A linear map that vanishes on the fixed elements vanishes on the fixed chains. -/
theorem map_mem_of_mem_fixedChains {H : Subgroup G} {W : Type*} [AddCommGroup W] [Module k W]
    {U : Submodule k W} (f : (X →₀ k) →ₗ[k] W)
    (h : ∀ x, H ≤ stabilizer G x → f (Finsupp.single x 1) ∈ U) {c : X →₀ k}
    (hc : c ∈ fixedChains k X H) : f c ∈ U := by
  have : fixedChains k X H ≤ U.comap f := by
    rw [fixedChains, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  exact this hc

theorem permRep_eq_self {H : Subgroup G} {c : X →₀ k} (hc : c ∈ fixedChains k X H) {g : G}
    (hg : g ∈ H) : permRep k G X g c = c := by
  have h := map_mem_of_mem_fixedChains (U := ⊥) (permRep k G X g - LinearMap.id) (H := H)
    (fun x hx => by
    rw [Submodule.mem_bot, LinearMap.sub_apply, permRep_single, LinearMap.id_apply,
      mem_stabilizer_iff.1 (hx hg), sub_self]) hc
  exact sub_eq_zero.1 h

theorem permRep_mem_fixedChains {x : X} {Y : Type*} [MulAction G Y] {c : Y →₀ k}
    (hc : c ∈ fixedChains k Y (stabilizer G x)) (g : G) :
    permRep k G Y g c ∈ fixedChains k Y (stabilizer G (g • x)) := by
  refine map_mem_of_mem_fixedChains (permRep k G Y g) (fun y hy => ?_) hc
  rw [permRep_single]
  refine single_mem_fixedChains ?_ _
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.map_mono hy

/-- **Equivariant choices.** If for every `x` there is a chain `v` with the property `T x v` that is
fixed by the stabilizer of `x`, and `T` is invariant, there is an equivariant linear map `s` such
that `T x (s x)` for all `x`. -/
theorem exists_equivariant {Y : Type*} [MulAction G Y] (T : X → (Y →₀ k) → Prop)
    (hT : ∀ (g : G) x v, T x v → T (g • x) (permRep k G Y g v))
    (h : ∀ x, ∃ v, T x v ∧ ∀ g ∈ stabilizer G x, permRep k G Y g v = v) :
    ∃ s : (X →₀ k) →ₗ[k] (Y →₀ k), (∀ g c, s (permRep k G X g c) = permRep k G Y g (s c)) ∧
      ∀ x, T x (s (Finsupp.single x 1)) := by
  choose v hv hv' using h
  let r (x : X) : X := (Quotient.mk (orbitRel G X) x).out
  have hr (x : X) : ∃ g : G, g • r x = x := by
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x))
    exact ⟨g⁻¹, by rw [inv_smul_eq_iff]; exact hg.symm⟩
  choose γ hγ using hr
  let s : (X →₀ k) →ₗ[k] (Y →₀ k) :=
    Finsupp.linearCombination k fun x => permRep k G Y (γ x) (v (r x))
  have hs (x : X) : s (Finsupp.single x 1) = permRep k G Y (γ x) (v (r x)) := by simp [s]
  refine ⟨s, fun g c => ?_, fun x => ?_⟩
  · have : s ∘ₗ permRep k G X g = permRep k G Y g ∘ₗ s := by
      ext x : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, permRep_single, hs]
      have hrg : r (g • x) = r x := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
      have hmem : (g * γ x)⁻¹ * γ (g • x) ∈ stabilizer G (r x) := by
        rw [mem_stabilizer_iff, mul_smul, ← hrg, hγ, hrg, mul_inv_rev, mul_smul, inv_smul_smul,
          inv_smul_eq_iff, hγ]
      have h := hv' (r x) _ hmem
      rw [map_mul, mul_apply_eq_comp] at h
      rw [hrg, ← mul_apply_eq_comp, ← map_mul]
      nth_rw 2 [← h]
      rw [permRep_apply_inv]
    exact LinearMap.congr_fun this c
  · rw [hs]
    have := hT (γ x) _ _ (hv (r x))
    rwa [hγ] at this

end PermRep

/-! ### Complexes of permutation modules -/

section Complex

variable {k : Type*} [CommRing k] {X : ℕ → Type*}

/-- The cycles of a sequence of maps `⋯ → k[X₂] → k[X₁] → k[X₀]`; all chains in degree `0` are
cycles. -/
noncomputable def cyclesAt (d : ∀ n, (X (n + 1) →₀ k) →ₗ[k] (X n →₀ k)) :
    ∀ n, Submodule k (X n →₀ k)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (d n)

variable (G : Type*) [Group G] [∀ n, MulAction G (X n)]
  (d : ∀ n, (X (n + 1) →₀ k) →ₗ[k] (X n →₀ k))

/-- A complex of permutation modules with equivariant boundary maps such that the stabilizer of a
basis element fixes all elements in its boundary. -/
structure IsPermComplex : Prop where
  /-- The composition of two boundary maps is zero. -/
  comp_zero : ∀ n c, d n (d (n + 1) c) = 0
  /-- The boundary maps are equivariant. -/
  equivariant : ∀ n (g : G) c, d n (permRep k G _ g c) = permRep k G _ g (d n c)
  /-- The stabilizer of `x` fixes the elements in the boundary of `x`. -/
  mem_fixedChains : ∀ n (x : X (n + 1)),
    d n (Finsupp.single x 1) ∈ fixedChains k (X n) (stabilizer G x)

variable {G}

/-- The subcomplex of the elements fixed by `H` is acyclic, also in degree `0`. -/
def IsFixedAcyclic (H : Subgroup G) : Prop :=
  ∀ n, ∀ z ∈ fixedChains k (X n) H, z ∈ cyclesAt d n →
    ∃ y ∈ fixedChains k (X (n + 1)) H, d n y = z

variable {d}

theorem IsPermComplex.map_mem_fixedChains (h : IsPermComplex G d) {n : ℕ} {H : Subgroup G}
    {c : X (n + 1) →₀ k} (hc : c ∈ fixedChains k _ H) : d n c ∈ fixedChains k _ H :=
  map_mem_of_mem_fixedChains (d n) (fun x hx => fixedChains_anti hx (h.mem_fixedChains n x)) hc

theorem IsPermComplex.map_mem_cyclesAt (h : IsPermComplex G d) (n : ℕ) (c : X (n + 1) →₀ k) :
    d n c ∈ cyclesAt d n := by
  cases n with
  | zero => trivial
  | succ n => exact h.comp_zero n c

/-- A restriction of the action to a subgroup. -/
theorem IsPermComplex.subgroup (h : IsPermComplex G d) (Q : Subgroup G) : IsPermComplex Q d where
  comp_zero := h.comp_zero
  equivariant n g c := h.equivariant n g.1 c
  mem_fixedChains n x := by
    have hsub : {y : X n | stabilizer G x ≤ stabilizer G y} ⊆
        {y : X n | stabilizer Q x ≤ stabilizer Q y} := fun y hy g hg => hy (x := g.1) hg
    exact Finsupp.supported_mono hsub (h.mem_fixedChains n x)

variable (d) in
/-- The maps `s : k[Xₙ] → k[Xₙ₊₁]` that can be continued to a partial contraction. -/
private structure IsGood (n : ℕ) (s : (X n →₀ k) →ₗ[k] (X (n + 1) →₀ k)) : Prop where
  equivariant : ∀ (g : G) c, s (permRep k G _ g c) = permRep k G _ g (s c)
  mem : ∀ x, s (Finsupp.single x 1) ∈ fixedChains k _ (stabilizer G x)
  apply : ∀ H : Subgroup G, H ≠ ⊥ → ∀ y ∈ fixedChains k _ H, y ∈ cyclesAt d n → d n (s y) = y

private theorem exists_isGood_zero (h : IsPermComplex G d)
    (hac : ∀ n (x : X n), stabilizer G x ≠ ⊥ → IsFixedAcyclic d (stabilizer G x)) :
    ∃ s, IsGood (G := G) d 0 s := by
  classical
  obtain ⟨s, hs, hs'⟩ := exists_equivariant (G := G) (X := X 0) (Y := X 1) (k := k)
    (fun x v => v ∈ fixedChains k _ (stabilizer G x) ∧
      (stabilizer G x ≠ ⊥ → d 0 v = Finsupp.single x 1)) (fun g x v hv => by
        refine ⟨permRep_mem_fixedChains hv.1 g, fun hx => ?_⟩
        rw [h.equivariant, hv.2 (fun h' => hx (by
          rw [stabilizer_smul_eq_stabilizer_map_conj, h', Subgroup.map_bot])), permRep_single])
    fun x => by
      by_cases hx : stabilizer G x = ⊥
      · exact ⟨0, ⟨zero_mem _, fun h' => (h' hx).elim⟩, fun _ _ => map_zero _⟩
      · obtain ⟨y, hy, hy'⟩ := hac 0 x hx 0 _ (single_mem_fixedChains le_rfl 1) trivial
        exact ⟨y, ⟨hy, fun _ => hy'⟩, fun g hg => permRep_eq_self hy hg⟩
  refine ⟨s, hs, fun x => (hs' x).1, fun H hH y hy _ => ?_⟩
  have := map_mem_of_mem_fixedChains (U := ⊥) (d 0 ∘ₗ s - LinearMap.id) (H := H) (fun x hx => by
    rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      (hs' x).2 (fun h' => hH (le_bot_iff.1 (hx.trans h'.le))), sub_self]) hy
  exact sub_eq_zero.1 this

private theorem IsGood.exists_succ (h : IsPermComplex G d)
    (hac : ∀ n (x : X n), stabilizer G x ≠ ⊥ → IsFixedAcyclic d (stabilizer G x)) {n : ℕ}
    {s : (X n →₀ k) →ₗ[k] (X (n + 1) →₀ k)} (hs : IsGood (G := G) d n s) :
    ∃ s', IsGood (G := G) d (n + 1) s' ∧ ∀ x : X (n + 1), stabilizer G x ≠ ⊥ →
      d (n + 1) (s' (Finsupp.single x 1)) + s (d n (Finsupp.single x 1)) = Finsupp.single x 1 := by
  classical
  have hsH (H : Subgroup G) (c) (hc : c ∈ fixedChains k _ H) : s c ∈ fixedChains k _ H :=
    map_mem_of_mem_fixedChains s (fun x hx => fixedChains_anti hx (hs.mem x)) hc
  obtain ⟨s', hs', hs''⟩ := exists_equivariant (G := G) (X := X (n + 1)) (Y := X (n + 2)) (k := k)
    (fun x v => v ∈ fixedChains k _ (stabilizer G x) ∧ (stabilizer G x ≠ ⊥ →
      d (n + 1) v + s (d n (Finsupp.single x 1)) = Finsupp.single x 1)) (fun g x v hv => by
        refine ⟨permRep_mem_fixedChains hv.1 g, fun hx => ?_⟩
        have := congrArg (permRep k G _ g) (hv.2 (fun h' => hx (by
          rw [stabilizer_smul_eq_stabilizer_map_conj, h', Subgroup.map_bot])))
        rwa [map_add, ← h.equivariant, ← hs.equivariant, ← h.equivariant, permRep_single] at this)
    fun x => by
      by_cases hx : stabilizer G x = ⊥
      · exact ⟨0, ⟨zero_mem _, fun h' => (h' hx).elim⟩, fun _ _ => map_zero _⟩
      · have hdx := h.mem_fixedChains n x
        obtain ⟨y, hy, hy'⟩ := hac (n + 1) x hx (n + 1)
          (Finsupp.single x 1 - s (d n (Finsupp.single x 1)))
          (sub_mem (single_mem_fixedChains le_rfl 1) (hsH _ _ hdx)) (by
            change d n _ = 0
            rw [map_sub, hs.apply _ hx _ hdx (h.map_mem_cyclesAt n _), sub_self])
        exact ⟨y, ⟨hy, fun _ => by rw [hy', sub_add_cancel]⟩, fun g hg => permRep_eq_self hy hg⟩
  refine ⟨s', ⟨hs', fun x => (hs'' x).1, fun H hH y hy hy' => ?_⟩, fun x hx => (hs'' x).2 hx⟩
  have := map_mem_of_mem_fixedChains (U := ⊥) (d (n + 1) ∘ₗ s' + s ∘ₗ d n - LinearMap.id) (H := H)
    (fun x hx => by
      rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.id_apply,
        (hs'' x).2 (fun h' => hH (le_bot_iff.1 (hx.trans h'.le))), sub_self]) hy
  have h' := sub_eq_zero.1 this
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    show d n y = 0 from hy', map_zero, add_zero] at h'
  exact h'

/-- **Partial contractions.** Let `⋯ → k[X₁] → k[X₀]` be a complex of permutation modules for `G` as
in `IsPermComplex`. If for all nontrivial stabilizers `H` of elements the complex of the elements
fixed by `H` is acyclic, then there are equivariant maps `sₙ : k[Xₙ] → k[Xₙ₊₁]` such that
`d s + s d` is the identity on all basis elements with nontrivial stabilizer. -/
theorem exists_partial_contraction (h : IsPermComplex G d)
    (hac : ∀ n (x : X n), stabilizer G x ≠ ⊥ → IsFixedAcyclic d (stabilizer G x)) :
    ∃ s : ∀ n, (X n →₀ k) →ₗ[k] (X (n + 1) →₀ k),
      (∀ n (g : G) c, s n (permRep k G _ g c) = permRep k G _ g (s n c)) ∧
      (∀ x : X 0, stabilizer G x ≠ ⊥ →
        d 0 (s 0 (Finsupp.single x 1)) = Finsupp.single x 1) ∧
      ∀ n (x : X (n + 1)), stabilizer G x ≠ ⊥ →
        d (n + 1) (s (n + 1) (Finsupp.single x 1)) + s n (d n (Finsupp.single x 1)) =
          Finsupp.single x 1 := by
  obtain ⟨s₀, hs₀⟩ := exists_isGood_zero h hac
  choose next hnext hrel using fun (n : ℕ) (s : {s // IsGood (G := G) d n s}) =>
    s.2.exists_succ h hac
  let S : ∀ n, {s // IsGood (G := G) d n s} := fun n =>
    Nat.rec ⟨s₀, hs₀⟩ (fun n s => ⟨next n s, hnext n s⟩) n
  refine ⟨fun n => (S n).1, fun n => (S n).2.equivariant, fun x hx => ?_, fun n x hx => ?_⟩
  · exact (S 0).2.apply _ hx _ (single_mem_fixedChains le_rfl 1) trivial
  · exact hrel n (S n) x hx

end Complex

/-! ### Averages over cosets -/

section Average

variable {k : Type*} [CommRing k] {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)

/-- The conjugate `g f g⁻¹` of a linear map. -/
noncomputable def conjMap (g : G) (f : V →ₗ[k] W) : V →ₗ[k] W := σ g ∘ₗ f ∘ₗ ρ g⁻¹

theorem conjMap_apply (g : G) (f : V →ₗ[k] W) (v : V) :
    conjMap ρ σ g f v = σ g (f (ρ g⁻¹ v)) := rfl

theorem conjMap_mul (g h : G) (f : V →ₗ[k] W) :
    conjMap ρ σ (g * h) f = conjMap ρ σ g (conjMap ρ σ h f) := by
  ext v
  simp [conjMap_apply, mul_inv_rev]

theorem conjMap_eq_self_iff {g : G} {f : V →ₗ[k] W} :
    conjMap ρ σ g f = f ↔ ∀ v, f (ρ g v) = σ g (f v) := by
  constructor
  · intro h v
    conv_lhs => rw [← h]
    rw [conjMap_apply, ← mul_apply_eq_comp (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]
  · intro h
    ext v
    rw [conjMap_apply, ← h, ← mul_apply_eq_comp (ρ g), ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]

variable (Q : Subgroup G) [Fintype (G ⧸ Q)]

/-- The sum of the conjugates of a linear map over representatives of the cosets of `Q`. -/
noncomputable def cosetSum : (V →ₗ[k] W) →+ (V →ₗ[k] W) where
  toFun f := ∑ q : G ⧸ Q, conjMap ρ σ q.out f
  map_zero' := Finset.sum_eq_zero fun q _ => by ext; simp [conjMap_apply]
  map_add' f f' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ext
    simp [conjMap_apply]

theorem cosetSum_apply (f : V →ₗ[k] W) :
    cosetSum ρ σ Q f = ∑ q : G ⧸ Q, conjMap ρ σ q.out f := rfl

/-- The sum of the conjugates of a `Q`-equivariant map is `G`-equivariant. -/
theorem cosetSum_equivariant {f : V →ₗ[k] W} (hf : ∀ g ∈ Q, ∀ v, f (ρ g v) = σ g (f v)) (g : G)
    (v : V) : cosetSum ρ σ Q f (ρ g v) = σ g (cosetSum ρ σ Q f v) := by
  refine (conjMap_eq_self_iff ρ σ).1 ?_ v
  have hout (a : G) : conjMap ρ σ a f = conjMap ρ σ (QuotientGroup.mk (s := Q) a).out f := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Q a
    rw [hh, conjMap_mul, (conjMap_eq_self_iff ρ σ).2 (hf h.1 h.2)]
  have hsum : conjMap ρ σ g (cosetSum ρ σ Q f) =
      ∑ q : G ⧸ Q, conjMap ρ σ g (conjMap ρ σ q.out f) := by
    ext v
    simp [cosetSum_apply, conjMap_apply]
  rw [hsum, cosetSum_apply]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
  rw [← conjMap_mul, hout]
  congr 3
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rfl

theorem cosetSum_id : cosetSum ρ ρ Q LinearMap.id = (Q.index : k) • LinearMap.id := by
  have (g : G) : conjMap ρ ρ g LinearMap.id = LinearMap.id :=
    (conjMap_eq_self_iff ρ ρ).2 fun _ => rfl
  rw [cosetSum_apply, Finset.sum_congr rfl fun q _ => this _, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  rfl

variable {ρ σ} {U : Type*} [AddCommGroup U] [Module k U] {τ : Representation k G U}

theorem comp_cosetSum {d : W →ₗ[k] U} (hd : ∀ g v, d (σ g v) = τ g (d v)) (f : V →ₗ[k] W) :
    cosetSum ρ τ Q (d ∘ₗ f) = d ∘ₗ cosetSum ρ σ Q f := by
  ext v
  simp [cosetSum_apply, conjMap_apply, hd]

theorem cosetSum_comp {d : U →ₗ[k] V} (hd : ∀ g v, d (τ g v) = ρ g (d v)) (f : V →ₗ[k] W) :
    cosetSum τ σ Q (f ∘ₗ d) = cosetSum ρ σ Q f ∘ₗ d := by
  ext v
  simp [cosetSum_apply, conjMap_apply, hd]

/-- The sum over the cosets of `Q` of the sum over the elements of `Q` is the sum over `G`. -/
theorem cosetSum_sum [Fintype G] [Fintype Q] (θ : V →ₗ[k] W) :
    cosetSum ρ σ Q (∑ h : Q, conjMap ρ σ h.1 θ) = ∑ g : G, conjMap ρ σ g θ := by
  classical
  rw [cosetSum_apply, ← Finset.sum_fiberwise Finset.univ (QuotientGroup.mk (s := Q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsum : conjMap ρ σ q.out (∑ h : Q, conjMap ρ σ h.1 θ) =
      ∑ h : Q, conjMap ρ σ q.out (conjMap ρ σ h.1 θ) := by
    ext v
    simp [conjMap_apply]
  rw [hsum]
  refine Finset.sum_bij (fun h _ => q.out * h.1) (fun h _ => ?_) (fun h _ h' _ e => ?_)
    (fun g hg => ?_) fun h _ => (conjMap_mul ρ σ _ _ _).symm
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [QuotientGroup.mk_mul_of_mem _ h.2]
    exact QuotientGroup.out_eq' q
  · exact Subtype.ext (mul_left_cancel e)
  · have hg : QuotientGroup.mk (s := Q) q.out = QuotientGroup.mk g :=
      (QuotientGroup.out_eq' q).trans (Finset.mem_filter.1 hg).2.symm
    exact ⟨⟨_, QuotientGroup.eq.1 hg⟩, Finset.mem_univ _, mul_inv_cancel_left _ _⟩

end Average

/-! ### Contractions modulo traces -/

section Trace

variable {k : Type*} [CommRing k]

/-- An equivariant endomorphism of a permutation module that vanishes on the basis elements with
nontrivial stabilizer is a trace. -/
theorem exists_sum_conjMap_eq {Q : Type*} [Group Q] [Fintype Q] {X : Type*} [MulAction Q X]
    (e : (X →₀ k) →ₗ[k] (X →₀ k)) (he : ∀ (g : Q) c, e (permRep k Q X g c) = permRep k Q X g (e c))
    (h0 : ∀ x, stabilizer Q x ≠ ⊥ → e (Finsupp.single x 1) = 0) :
    ∃ θ : (X →₀ k) →ₗ[k] (X →₀ k),
      ∑ g : Q, conjMap (permRep k Q X) (permRep k Q X) g θ = e := by
  classical
  let r (x : X) : X := (Quotient.mk (orbitRel Q X) x).out
  have hrg (g : Q) (x : X) : r (g • x) = r x := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
  let θ : (X →₀ k) →ₗ[k] (X →₀ k) :=
    Finsupp.linearCombination k fun x => if r x = x then e (Finsupp.single x 1) else 0
  have hθ (x : X) : θ (Finsupp.single x 1) = if r x = x then e (Finsupp.single x 1) else 0 := by
    simp [θ]
  refine ⟨θ, ?_⟩
  ext x : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply, conjMap_apply,
    permRep_single, hθ, hrg]
  by_cases hx : stabilizer Q x = ⊥
  · obtain ⟨g, hg⟩ : ∃ g : Q, g • x = r x := by
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel Q X) x))
      exact ⟨g, hg⟩
    rw [Finset.sum_eq_single g⁻¹ (fun h _ hh => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
    · rw [inv_inv, ite_eq_left hg.symm, ← permRep_single, he, permRep_inv_apply]
    · rw [ite_eq_right, map_zero]
      intro h'
      rw [← hg] at h'
      refine hh ?_
      have : h * g ∈ stabilizer Q x := by rw [mem_stabilizer_iff, mul_smul, h', smul_inv_smul]
      rw [hx, Subgroup.mem_bot] at this
      exact eq_inv_of_mul_eq_one_left this
  · rw [h0 x hx]
    refine Finset.sum_eq_zero fun g _ => ?_
    have : e (Finsupp.single (g⁻¹ • x) 1) = 0 := by rw [← permRep_single, he, h0 x hx, map_zero]
    rw [this, ite_self, map_zero]

private theorem exists_defects {Q : Type*} [Group Q] [Fintype Q] {X : ℕ → Type*}
    [∀ n, MulAction Q (X n)] {d : ∀ n, (X (n + 1) →₀ k) →ₗ[k] (X n →₀ k)} (h : IsPermComplex Q d)
    (s : ∀ n, (X n →₀ k) →ₗ[k] (X (n + 1) →₀ k))
    (hs : ∀ n (g : Q) c, s n (permRep k Q _ g c) = permRep k Q _ g (s n c))
    (hs0 : ∀ x : X 0, stabilizer Q x ≠ ⊥ → d 0 (s 0 (Finsupp.single x 1)) = Finsupp.single x 1)
    (hs1 : ∀ n (x : X (n + 1)), stabilizer Q x ≠ ⊥ →
      d (n + 1) (s (n + 1) (Finsupp.single x 1)) + s n (d n (Finsupp.single x 1)) =
        Finsupp.single x 1) :
    (∃ θ : (X 0 →₀ k) →ₗ[k] (X 0 →₀ k),
      ∑ g : Q, conjMap (permRep k Q _) (permRep k Q _) g θ = LinearMap.id - d 0 ∘ₗ s 0) ∧
      ∀ n, ∃ θ : (X (n + 1) →₀ k) →ₗ[k] (X (n + 1) →₀ k),
        ∑ g : Q, conjMap (permRep k Q _) (permRep k Q _) g θ =
          LinearMap.id - (d (n + 1) ∘ₗ s (n + 1) + s n ∘ₗ d n) := by
  let e₀ : (X 0 →₀ k) →ₗ[k] (X 0 →₀ k) := LinearMap.id - d 0 ∘ₗ s 0
  let e₁ (n : ℕ) : (X (n + 1) →₀ k) →ₗ[k] (X (n + 1) →₀ k) :=
    LinearMap.id - (d (n + 1) ∘ₗ s (n + 1) + s n ∘ₗ d n)
  have h0 (g : Q) (c : X 0 →₀ k) : e₀ (permRep k Q _ g c) =
      permRep k Q _ g (e₀ c) := by
    have h₁ : d 0 (s 0 (permRep k Q _ g c)) = permRep k Q _ g (d 0 (s 0 c)) :=
      (congrArg _ (hs 0 g c)).trans (h.equivariant 0 g _)
    exact (congrArg _ h₁).trans (map_sub (permRep k Q _ g) _ _).symm
  have h1 (n : ℕ) (g : Q) (c : X (n + 1) →₀ k) :
      (e₁ n) (permRep k Q _ g c) =
        permRep k Q _ g (e₁ n c) := by
    have h₁ : d (n + 1) (s (n + 1) (permRep k Q _ g c)) =
        permRep k Q _ g (d (n + 1) (s (n + 1) c)) :=
      (congrArg _ (hs (n + 1) g c)).trans (h.equivariant (n + 1) g _)
    have h₂ : s n (d n (permRep k Q _ g c)) = permRep k Q _ g (s n (d n c)) :=
      (congrArg _ (h.equivariant n g c)).trans (hs n g _)
    exact (congrArg _ ((congrArg₂ _ h₁ h₂).trans (map_add (permRep k Q _ g) _ _).symm)).trans
      (map_sub (permRep k Q _ g) _ _).symm
  have h0' (x : X 0) (hx : stabilizer Q x ≠ ⊥) :
      e₀ (Finsupp.single x 1) = 0 := sub_eq_zero.2 (hs0 x hx).symm
  have h1' (n : ℕ) (x : X (n + 1)) (hx : stabilizer Q x ≠ ⊥) :
      (e₁ n) (Finsupp.single x 1) = 0 :=
    sub_eq_zero.2 (hs1 n x hx).symm
  exact ⟨exists_sum_conjMap_eq e₀ h0 h0', fun n => exists_sum_conjMap_eq (e₁ n) (h1 n) (h1' n)⟩

private theorem sum_conjMap_smul {G : Type*} [Group G] [Fintype G] (Q : Subgroup G) [Fintype Q]
    [Fintype (G ⧸ Q)] {X : Type*} [MulAction G X] (v : k) (θ : (X →₀ k) →ₗ[k] (X →₀ k)) :
    ∑ g : G, conjMap (permRep k G _) (permRep k G _) g (v • θ) =
      v • cosetSum (permRep k G X) (permRep k G X) Q
        (∑ g : Q, conjMap (permRep k Q _) (permRep k Q _) g θ) := by
  refine Eq.trans ?_ (congrArg (v • ·) (cosetSum_sum Q θ).symm)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => LinearMap.ext fun c => ?_
  rw [conjMap_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  rfl

variable {G : Type*} [Group G] {X : ℕ → Type*} [∀ n, MulAction G (X n)]
  {d : ∀ n, (X (n + 1) →₀ k) →ₗ[k] (X n →₀ k)}

/-- **Contractions modulo traces.** Let `⋯ → k[X₁] → k[X₀]` be a complex of permutation modules for
a finite group `G` as in `IsPermComplex`. Let `Q` be a subgroup whose index is a unit of `k`, and
suppose that for all nontrivial stabilizers `H` in `Q` of elements the complex of the elements
fixed by `H` is acyclic. Then there are `G`-equivariant maps `sₙ : k[Xₙ] → k[Xₙ₊₁]` and in
every degree a `k`-linear map `θ` with `d s + s d + ∑ g, g θ g⁻¹ = 1`. -/
theorem exists_contraction_modulo_trace [Fintype G] (h : IsPermComplex G d) (Q : Subgroup G)
    (hQ : IsUnit (Q.index : k))
    (hac : ∀ n (x : X n), stabilizer Q x ≠ ⊥ → IsFixedAcyclic d (stabilizer Q x)) :
    ∃ s : ∀ n, (X n →₀ k) →ₗ[k] (X (n + 1) →₀ k),
      (∀ n (g : G) c, s n (permRep k G _ g c) = permRep k G _ g (s n c)) ∧
      (∃ θ, d 0 ∘ₗ s 0 + ∑ g : G, conjMap (permRep k G _) (permRep k G _) g θ = LinearMap.id) ∧
      ∀ n, ∃ θ, d (n + 1) ∘ₗ s (n + 1) + s n ∘ₗ d n +
        ∑ g : G, conjMap (permRep k G _) (permRep k G _) g θ = LinearMap.id := by
  classical
  obtain ⟨u, hu⟩ := hQ
  obtain ⟨s, hs, hs0, hs1⟩ := exists_partial_contraction (h.subgroup Q) hac
  have hd (n : ℕ) (g : G) (c) := h.equivariant n g c
  obtain ⟨⟨θ₀, hθ0⟩, hθ1⟩ := exists_defects (h.subgroup Q) s hs hs0 hs1
  let v : k := ((u⁻¹ : kˣ) : k)
  have hv (n : ℕ) : v • cosetSum (permRep k G (X n)) (permRep k G (X n)) Q LinearMap.id =
      LinearMap.id := by
    rw [cosetSum_id, smul_smul, ← hu, Units.inv_mul, one_smul]
  refine ⟨fun n => v • cosetSum (permRep k G _) (permRep k G _) Q (s n),
    fun n g c => ?_, ⟨v • θ₀, ?_⟩, fun n => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      cosetSum_equivariant _ _ Q fun g hg c => hs n ⟨g, hg⟩ c]
  · rw [sum_conjMap_smul Q, LinearMap.comp_smul, ← comp_cosetSum Q (hd 0), ← smul_add, ← map_add,
      hθ0]
    refine Eq.trans ?_ (hv 0)
    congr 2
    abel
  · obtain ⟨θ, hθ⟩ := hθ1 n
    refine ⟨v • θ, ?_⟩
    rw [sum_conjMap_smul Q, LinearMap.comp_smul, LinearMap.smul_comp,
      ← comp_cosetSum Q (hd (n + 1)),
      ← cosetSum_comp Q (hd n), ← smul_add, ← smul_add, ← map_add, ← map_add, hθ]
    refine Eq.trans ?_ (hv (n + 1))
    congr 2
    abel

end Trace

end TopComb.SubgroupComplexes
