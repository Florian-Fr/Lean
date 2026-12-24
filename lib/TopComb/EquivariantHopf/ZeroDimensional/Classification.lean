module

public import TopComb.EquivariantHopf.ZeroDimensional.Assumptions

/-!
# Homotopy classification with groups `K` such that `n(K) = 0`

T. tom Dieck, *Transformation Groups*, (4.11)(iv), p. 126, for a finite group `G`. The condition
`1 + dim X^{>K} < n(K)` includes `n(K) > 0`. Here it is required only for the groups
`K ∈ φ(G, X, Y)` with `n(K) > 0`, and the groups with `n(K) = 0` are treated by the maps
`π₀(f^K)`.

* `TopComb.IsGHomotopyOn.exists_addClass_of_discrete`: the step of the induction for a group `H`
  such that `X^H` is discrete.
* `TopComb.HopfAssumptions.isGHomotopic_iff_joined`: `f₀` and `f₁` are `G`-homotopic if and only if
  `d(f₀^K) = d(f₁^K)` for `n(K) > 0` and `π₀(f₀^K) = π₀(f₁^K)` for `n(K) = 0`.
* `TopComb.ZeroHopfAssumptions.isGHomotopic_iff_degree`: the degrees suffice if `d(f₀^K) ≠ 0` for
  `n(K) = 0`; this holds for all maps if `WK ≠ 1` (`TopComb.ZeroHopfAssumptions.degree_eq_one_or`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X]
  [ContinuousSMul G Y] {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {n : Subgroup G → ℕ}
  {H : Subgroup G}

/-- **A homotopy on a discrete set with free action.** Let `W` act on the discrete space `S` and on
`T`, let `B ⊆ S` be invariant and let `W` act freely on `S ∖ B`. If `f₀, f₁ : S → T` are `W`-maps
and `f₀(s)`, `f₁(s)` are joined by a path for all `s`, a `W`-homotopy between `f₀` and `f₁` on `B`
extends to a `W`-homotopy on `S`. -/
theorem exists_homotopy_of_discrete {W S T : Type} [Group W] [MulAction W S] [MulAction W T]
    [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace T] [ContinuousConstSMul W T]
    {B : Set S} (hB : ∀ (w : W) s, w • s ∈ B ↔ s ∈ B)
    (hfree : ∀ s ∉ B, MulAction.stabilizer W s = ⊥) {f₀ f₁ : S → T}
    (hf₀ : ∀ (w : W) s, f₀ (w • s) = w • f₀ s) (hf₁ : ∀ (w : W) s, f₁ (w • s) = w • f₁ s)
    (hj : ∀ s, Joined (f₀ s) (f₁ s)) (h : I × S → T) (hc : ContinuousOn h (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ s ∈ B, h (t, w • s) = w • h (t, s))
    (h0 : ∀ s ∈ B, h (0, s) = f₀ s) (h1 : ∀ s ∈ B, h (1, s) = f₁ s) :
    ∃ F : C(I × S, T), (∀ (w : W) t s, F (t, w • s) = w • F (t, s)) ∧
      (∀ s, F (0, s) = f₀ s) ∧ (∀ s, F (1, s) = f₁ s) ∧ ∀ t, ∀ s ∈ B, F (t, s) = h (t, s) := by
  classical
  -- a representative `r s` in each orbit, and `c s` with `c s • r s = s`
  let r : S → S := fun s ↦ Quotient.out (Quotient.mk (MulAction.orbitRel W S) s)
  have hr (w : W) (s : S) : r (w • s) = r s :=
    congrArg (Quotient.out (s := MulAction.orbitRel W S))
      (Quotient.sound (s := MulAction.orbitRel W S) ⟨w, rfl⟩)
  have hrs (s : S) : ∃ w : W, w • r s = s :=
    MulAction.orbitRel_apply.1 ((MulAction.orbitRel W S).symm
      (Quotient.mk_out (s := MulAction.orbitRel W S) s))
  choose c hcr using hrs
  have hcw (w : W) (s : S) (hs : s ∉ B) : c (w • s) = w * c s := by
    have hrB : r s ∉ B := fun hr ↦ hs (hcr s ▸ (hB (c s) _).2 hr)
    have h2 : ((w * c s)⁻¹ * c (w • s)) • r s = r s := by
      rw [mul_smul, inv_smul_eq_iff, mul_smul, hcr s, ← hr w s]
      exact hcr (w • s)
    have h3 : (w * c s)⁻¹ * c (w • s) ∈ MulAction.stabilizer W (r s) := h2
    rw [hfree _ hrB, Subgroup.mem_bot, inv_mul_eq_one] at h3
    exact h3.symm
  let F : I × S → T := fun p ↦
    if p.2 ∈ B then h p else c p.2 • (hj (r p.2)).somePath p.1
  have hFB (t : I) (s : S) (hs : s ∈ B) : F (t, s) = h (t, s) := ite_eq_left hs
  have hFn (t : I) (s : S) (hs : s ∉ B) : F (t, s) = c s • (hj (r s)).somePath t :=
    ite_eq_right hs
  refine ⟨⟨F, continuous_prod_of_discrete_right.2 fun s ↦ ?_⟩, fun w t s ↦ ?_, fun s ↦ ?_,
    fun s ↦ ?_, hFB⟩
  · by_cases hs : s ∈ B
    · simp only [hFB _ s hs]
      exact hc.comp_continuous (by fun_prop) fun t ↦ ⟨mem_univ _, hs⟩
    · simp only [hFn _ s hs]
      exact (hj (r s)).somePath.continuous.const_smul (c s)
  · change F (t, w • s) = w • F (t, s)
    by_cases hs : s ∈ B
    · rw [hFB t s hs, hFB t _ ((hB w s).2 hs), hG w t s hs]
    · rw [hFn t s hs, hFn t _ fun h ↦ hs ((hB w s).1 h), hcw w s hs, hr, mul_smul]
  · change F (0, s) = f₀ s
    by_cases hs : s ∈ B
    · rw [hFB 0 s hs, h0 s hs]
    · rw [hFn 0 s hs, Path.source, ← hf₀, hcr]
  · change F (1, s) = f₁ s
    by_cases hs : s ∈ B
    · rw [hFB 1 s hs, h1 s hs]
    · rw [hFn 1 s hs, Path.target, ← hf₁, hcr]

section Step

variable [T2Space X] [Finite G] {𝔉 : Set (Subgroup G)} {f₀ f₁ : GMap G X Y}

/-- **The step of II(4.11)(iv) for a discrete fixed set.** If `X^H` is discrete and `f₀^H(x)`,
`f₁^H(x)` are joined by a path in `Y^H` for all `x`, a `G`-homotopy on `X(𝔉)` extends to one on
`X(𝔉 ∪ (H))`. -/
theorem IsGHomotopyOn.exists_addClass_of_discrete (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)
    (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉)
    (hD : DiscreteTopology (MulAction.fixedPoints H X))
    (hj : ∀ x : MulAction.fixedPoints H X, Joined (f₀.fixed H x) (f₁.fixed H x)) {h : I × X → Y}
    (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) : ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' :=
  hh.exists_addClass (K.isSubcomplex_of_isClosedFamily h𝔉) h𝔉 hH' fun h' hc hG h0 h1 ↦
    exists_homotopy_of_discrete
      (B := ((↑) : MulAction.fixedPoints H X → X) ⁻¹' isotropyIn (X := X) 𝔉)
      (fun w s ↦ by
        induction w using QuotientGroup.induction_on with | H g =>
        exact mem_isotropyIn_smul_iff h𝔉 (g : G) _)
      (fun s hs ↦ weyl_stabilizer_eq_bot hH' s hs) (fixedPointsMap_smul f₀.1 f₀.2 H)
      (fixedPointsMap_smul f₁.1 f₁.2 H) hj h' hc hG h0 h1

end Step

namespace HopfAssumptions

variable [T2Space X] [Finite G] (A : HopfAssumptions K Y n)

include A

/-- **The induction for II(4.11)(iv) with groups of dimension zero.** Suppose that
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)` with `n(K) > 0`. If `d(f₀^K) = d(f₁^K)` for
these groups and `π₀(f₀^K) = π₀(f₁^K)` for the groups `K` in `φ(G, X, Y)` with `n(K) = 0`, then
`f₀` and `f₁` are `G`-homotopic. -/
theorem isGHomotopic_of_joined (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H → fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y)
    (hd : ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H),
      O.degree hH h0 f₀ = O.degree hH h0 f₁)
    (hj : ∀ H ∈ hopfSupport X Y n, n H = 0 → ∀ x : MulAction.fixedPoints H X,
      Joined (f₀.fixed H x) (f₁.fixed H x)) : IsGHomotopic G f₀.1 f₁.1 := by
  have h𝔉₀ : IsClosedFamily (∅ : Set (Subgroup G)) :=
    ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨h, hh⟩ := h𝔉₀.induction (P := fun 𝔉 ↦ ∃ h, IsGHomotopyOn f₀ f₁ 𝔉 h)
    ⟨fun p ↦ f₀.1 p.2, by fun_prop, fun _ _ _ h ↦ absurd h (notMem_empty _),
      fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩ (by
    rintro 𝔉 H h𝔉 hH hH' - ⟨h, hh⟩
    by_cases hi : H ∈ isotropyTypes G X
    · by_cases hs : H ∈ hopfSupport X Y n
      · rcases Nat.eq_zero_or_pos (n H) with h0 | h0
        · exact hh.exists_addClass_of_discrete K h𝔉 hH' (A.discreteTopology hi h0)
            (hj H hs h0)
        · exact (A.orbit O hs h0).exists_homotopy_of_pos h0 (hdim H hs h0) h𝔉 hH hH'
            (hd H hs h0) hh
      · refine exists_homotopy_addClass_of_connected h𝔉 hH' (A.dim_le H hi) (A.nonempty H hi)
          (fun k hk y ↦ ?_) hh
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
        · exact A.connected H hi k hk' y
        · by_contra hn
          exact hs ⟨hi, y, not_subsingleton_iff_nontrivial.1 hn⟩
    · have he : isotropyIn (X := X) (addClass 𝔉 H) ⊆ isotropyIn (X := X) 𝔉 := by
        intro x hx
        by_contra hx'
        obtain ⟨g, hg⟩ := ((mem_isotropyIn_addClass_iff h𝔉 hH' x).1 hx).resolve_left hx'
        exact hi ⟨_, stabilizer_eq_of_notMem hH' hg
          fun h ↦ hx' ((mem_isotropyIn_smul_iff h𝔉 _ _).1 h)⟩
      exact ⟨h, hh.continuousOn.mono (prod_mono_right he),
        fun g t x hx ↦ hh.map_smul g t x (he hx), fun x hx ↦ hh.map_zero x (he hx),
        fun x hx ↦ hh.map_one x (he hx)⟩)
  have hu (x : X) : x ∈ isotropyIn (X := X) (univ : Set (Subgroup G)) := mem_univ _
  exact ⟨⟨h, continuousOn_univ.1 (hh.continuousOn.mono fun p _ ↦ ⟨mem_univ _, hu p.2⟩)⟩,
    fun g t x ↦ hh.map_smul g t x (hu x), fun x ↦ hh.map_zero x (hu x),
    fun x ↦ hh.map_one x (hu x)⟩

/-- **II(4.11)(iv) with groups of dimension zero.** Suppose that `1 + dim X^{>K} < n(K)` for all `K`
in `φ(G, X, Y)` with `n(K) > 0`. Two `G`-maps `f₀, f₁ : X → Y` are `G`-homotopic if and only if
`d(f₀^K) = d(f₁^K)` for these groups `K` and, for the groups `K` in `φ(G, X, Y)` with `n(K) = 0`,
the points `f₀(x)` and `f₁(x)` lie in the same path component of `Y^K` for all `x ∈ X^K`. -/
theorem isGHomotopic_iff_joined (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H → fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y) : IsGHomotopic G f₀.1 f₁.1 ↔
      (∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H),
        O.degree hH h0 f₀ = O.degree hH h0 f₁) ∧
      ∀ H ∈ hopfSupport X Y n, n H = 0 → ∀ x : MulAction.fixedPoints H X,
        Joined (f₀.fixed H x) (f₁.fixed H x) :=
  ⟨fun h ↦ ⟨fun _ hH h0 ↦ O.degree_eq_of_isGHomotopic hH h0 h,
    fun H _ _ ↦ joined_fixed_of_isGHomotopic h H⟩,
    fun h ↦ A.isGHomotopic_of_joined O hdim f₀ f₁ h.1 h.2⟩

end HopfAssumptions

namespace ZeroHopfAssumptions

variable [T2Space X] [Finite G] (A : ZeroHopfAssumptions K Y n)

include A

/-- **II(4.11)(iv) with degrees for `n(K) = 0`.** Suppose that `1 + dim X^{>K} < n(K)` for all `K`
in `φ(G, X, Y)` with `n(K) > 0`, and that `WK ≠ 1` or `d(f₀^K) ≠ 0` for all `K` in `φ(G, X, Y)` with
`n(K) = 0`. Then `f₀` and `f₁` are `G`-homotopic if and only if `d(f₀^K) = d(f₁^K)` for all `K` in
`φ(G, X, Y)`. -/
theorem isGHomotopic_iff_degree (O : HopfOrientation G X Y n) (O' : ZeroHopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H → fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y)
    (hW : ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0),
      Nontrivial (NormalizerQuotient H) ∨ O'.degree hH h0 f₀ ≠ 0) :
    IsGHomotopic G f₀.1 f₁.1 ↔
      (∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H),
        O.degree hH h0 f₀ = O.degree hH h0 f₁) ∧
      ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0),
        O'.degree hH h0 f₀ = O'.degree hH h0 f₁ := by
  refine ⟨fun h ↦ ⟨fun _ hH h0 ↦ O.degree_eq_of_isGHomotopic hH h0 h,
    fun _ hH h0 ↦ O'.degree_eq_of_isGHomotopic hH h0 h⟩, fun h ↦
      A.isGHomotopic_of_joined O hdim f₀ f₁ h.1 fun H hH h0 ↦
        joined_of_reducedDegree_eq _ _ (h.2 H hH h0) ?_⟩
  rcases hW H hH h0 with hw | hw
  · obtain ⟨w, hw⟩ := exists_ne (1 : NormalizerQuotient H)
    intro h
    rcases A.degree_eq_one_or O' hH h0 hw f₀ with e | e
    · exact one_ne_zero (e.symm.trans h)
    · exact neg_ne_zero.2 one_ne_zero (e.symm.trans h)
  · exact hw

end ZeroHopfAssumptions

end TopComb
