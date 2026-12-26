module

public import TauCeti.LinearAlgebra.Trace.Exact
public import TopComb.CohenMacaulay.TopHomology
public import Mathlib.RepresentationTheory.Character

/-!
# Groups acting on the homology of a simplicial complex

A group that acts on the vertices of a finite simplicial complex and preserves the faces acts on the
reduced simplicial homology with coefficients in a field `k`.

* `TopComb.redHomRep k hS d`: the representation on `H̃_d(S; k)`.
* `TopComb.sum_trace_redHom_map`: **the Hopf trace formula** in terms of the traces on the chains.
* `TopComb.trace_chainMap_eq_ncard`: if a vertex map fixes every vertex of all faces that it maps to
  themselves, its trace on the chains counts the faces whose vertices are fixed.
* `TopComb.sum_character_redHomRep`: if every group element fixes the vertices of all faces that it
  maps to themselves, the alternating sum of the characters at `g` is the reduced Euler
  characteristic of the complex of the faces with fixed vertices.
* `TopComb.character_redHomRep_of_isAcyclicBelow`: the character in the case where only the homology
  in the top degree is different from zero.

## References

* R. P. Stanley, *Some aspects of groups acting on finite posets*, J. Combin. Theory Ser. A 32
  (1982), 132–161.
-/

@[expose] public section

noncomputable section

open Finset Finsupp PreAbstractSimplicialComplex

namespace TopComb

open SetChain

variable {ι : Type*} [LinearOrder ι]

/-! ### The trace formula for a vertex map -/

section Trace

variable {k : Type*} [Field k] {S : Set (Finset ι)}

/-- The trace of the restriction of a linear map to an invariant subspace. -/
def traceOn {V : Type*} [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) (U : Submodule k V)
    (hU : ∀ x ∈ U, φ x ∈ U) : k :=
  LinearMap.trace k U (φ.restrict hU)

theorem traceOn_eq_zero_of_eq_bot {V : Type*} [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
    {U : Submodule k V} (hU : ∀ x ∈ U, φ x ∈ U) (h : U = ⊥) : traceOn φ U hU = 0 := by
  subst h
  rw [traceOn, Subsingleton.elim (φ.restrict hU) 0, map_zero]

theorem traceOn_congr {V : Type*} [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
    {U U' : Submodule k V} (h : U = U') (hU : ∀ x ∈ U, φ x ∈ U) (hU' : ∀ x ∈ U', φ x ∈ U') :
    traceOn φ U hU = traceOn φ U' hU' := by
  subst h
  rfl

/-- The trace on an invariant subspace `U` is the sum of the traces on the kernel and on the image
of a linear map that commutes with the endomorphism. -/
theorem traceOn_eq_add_map {V : Type*} [AddCommGroup V] [Module k V] (φ β : V →ₗ[k] V)
    (hφ : ∀ x, β (φ x) = φ (β x)) (U : Submodule k V) [FiniteDimensional k U]
    (hU : ∀ x ∈ U, φ x ∈ U) (hK : ∀ x ∈ U ⊓ LinearMap.ker β, φ x ∈ U ⊓ LinearMap.ker β)
    (hM : ∀ x ∈ U.map β, φ x ∈ U.map β) :
    traceOn φ U hU = traceOn φ (U ⊓ LinearMap.ker β) hK + traceOn φ (U.map β) hM := by
  have hsurj : Function.Surjective (β.submoduleMap U) := β.submoduleMap_surjective U
  have hex : Function.Exact (Submodule.inclusion (inf_le_left : U ⊓ LinearMap.ker β ≤ U))
      (β.submoduleMap U) := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x.1, x.2, congrArg Subtype.val hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2.2
  exact LinearMap.trace_eq_add_of_exact (Submodule.inclusion_injective _) hsurj hex rfl
    (LinearMap.ext fun x => Subtype.ext (hφ x.1))

/-- The trace on an invariant subspace `U` is the sum of the traces on the kernel and on the image
of a surjective map from `U` that is compatible with an endomorphism of the target. -/
theorem traceOn_eq_add_of_surjective {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (φ : V →ₗ[k] V) {U U' : Submodule k V} [FiniteDimensional k U] (hle : U' ≤ U)
    (hU : ∀ x ∈ U, φ x ∈ U) (hU' : ∀ x ∈ U', φ x ∈ U') (π : U →ₗ[k] W) (ψ : W →ₗ[k] W)
    (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ (x : V) ∈ U')
    (hψ : ∀ x, π (φ.restrict hU x) = ψ (π x)) :
    traceOn φ U hU = traceOn φ U' hU' + LinearMap.trace k W ψ := by
  have hex : Function.Exact (Submodule.inclusion hle) π := by
    intro x
    rw [hker]
    constructor
    · exact fun hx => ⟨⟨x.1, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  exact LinearMap.trace_eq_add_of_exact (Submodule.inclusion_injective _) hπ hex rfl
    (LinearMap.ext hψ)

variable {f : ι → ι} (hf : Function.Injective f) (hS : ∀ s ∈ S, s.image f ∈ S)

include hf hS

theorem chainMap_mem_supported (n : ℕ) :
    ∀ c ∈ Finsupp.supported k k (faces S n), chainMap k f c ∈ Finsupp.supported k k (faces S n) :=
  fun _ hc => supp_chainMap k hf hS hc

theorem chainMap_mem_cyclesOfCard (n : ℕ) :
    ∀ c ∈ cyclesOfCard k S n, chainMap k f c ∈ cyclesOfCard k S n := fun c hc =>
  ⟨supp_chainMap k hf hS hc.1, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, bd_chainMap k hf, hc.2, map_zero]⟩

theorem chainMap_mem_map_bd (n : ℕ) :
    ∀ c ∈ (Finsupp.supported k k (faces S n)).map (bd k),
      chainMap k f c ∈ (Finsupp.supported k k (faces S n)).map (bd k) := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨_, supp_chainMap k hf hS hc, bd_chainMap k hf c⟩

/-- The trace of a vertex map on the chains, if it fixes the vertices of all faces that it maps to
themselves: the number of the faces whose vertices are fixed. -/
theorem trace_chainMap_eq_ncard (hreg : ∀ s ∈ S, s.image f = s → ∀ v ∈ s, f v = v) (n : ℕ)
    (hfin : (faces S n).Finite) :
    traceOn (chainMap k f) (Finsupp.supported k k (faces S n)) (chainMap_mem_supported hf hS n) =
      (faces {s ∈ S | ∀ v ∈ s, f v = v} n).ncard := by
  classical
  have := hfin.to_subtype
  have := Fintype.ofFinite (faces S n)
  let b : Module.Basis (faces S n) k (Finsupp.supported k k (faces S n)) :=
    ⟨Finsupp.supportedEquivFinsupp _⟩
  have hb (s : faces S n) : (b s : Finset ι →₀ k) = single s.1 1 := by
    exact Finsupp.supportedEquivFinsupp_symm_single (R := k) (M := k) (faces S n) s 1
  have hdiag (s : faces S n) : LinearMap.toMatrix b b ((chainMap k f).restrict
      (chainMap_mem_supported hf hS n)) s s = if ∀ v ∈ s.1, f v = v then 1 else 0 := by
    rw [LinearMap.toMatrix_apply]
    change (chainMap k f (b s : Finset ι →₀ k)) s.1 = _
    rw [hb, chainMap_single, one_smul]
    have himg : ((s.1.sort (· ≤ ·)).map f).toFinset = s.1.image f := by
      ext x
      simp
    split_ifs with h
    · rw [(List.map_congr_left fun v hv => h v ((mem_sort _).1 hv) : _ = (s.1.sort _).map id),
        List.map_id, oriented_sort, single_eq_same]
    · refine oriented_apply_of_ne k fun h' => h (hreg s.1 s.2.1 ?_)
      rw [← himg, ← h']
  rw [traceOn, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  simp only [Matrix.diag_apply, hdiag]
  rw [sum_boole, ← Set.ncard_coe_finset]
  congr 1
  refine (Set.ncard_congr (fun s _ => s.1) ?_ ?_ ?_)
  · rintro ⟨s, hs⟩ h
    exact ⟨⟨hs.1, (mem_filter.1 (mem_coe.1 h)).2⟩, hs.2⟩
  · exact fun s t _ _ h => Subtype.ext h
  · exact fun s hs => ⟨⟨s, hs.1.1, hs.2⟩, by simpa using hs.1.2, rfl⟩

theorem trace_supported_succ (n : ℕ)
    (hfin : (faces S (n + 1)).Finite) :
    traceOn (chainMap k f) (Finsupp.supported k k (faces S (n + 1)))
        (chainMap_mem_supported hf hS _) =
      traceOn (chainMap k f) (cyclesOfCard k S (n + 1)) (chainMap_mem_cyclesOfCard hf hS _) +
        traceOn (chainMap k f) ((Finsupp.supported k k (faces S (n + 1))).map (bd k))
          (chainMap_mem_map_bd hf hS _) := by
  have := hfin.to_subtype
  have : FiniteDimensional k (Finsupp.supported k k (faces S (n + 1))) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  exact traceOn_eq_add_map (chainMap k f) (bd k) (bd_chainMap k hf) _ _ _ _

theorem trace_cyclesOfCard_succ (hdown : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ)
    (hfin : (faces S (d + 1)).Finite) :
    traceOn (chainMap k f) (cyclesOfCard k S (d + 1)) (chainMap_mem_cyclesOfCard hf hS _) =
      traceOn (chainMap k f) ((Finsupp.supported k k (faces S (d + 2))).map (bd k))
          (chainMap_mem_map_bd hf hS _) +
        LinearMap.trace k (RedHom k S d) (RedHom.map hf hS d) := by
  have := hfin.to_subtype
  have : FiniteDimensional k (Finsupp.supported k k (faces S (d + 1))) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have : FiniteDimensional k (cyclesOfCard k S (d + 1)) :=
    Submodule.finiteDimensional_of_le (inf_le_left :
      cyclesOfCard k S (d + 1) ≤ Finsupp.supported k k (faces S (d + 1)))
  have hle : (Finsupp.supported k k (faces S (d + 2))).map (bd k) ≤ cyclesOfCard k S (d + 1) := by
    rintro _ ⟨c, hc, rfl⟩
    exact bd_mem_cycles hdown hc
  exact traceOn_eq_add_of_surjective (chainMap k f) hle _ _ (homClass k S d) _
    (homClass_surjective d) (fun x => homClass_eq_zero_iff) fun x => rfl

/-- **The Hopf trace formula.** Let `S` be a finite family of finite sets with at most `N` elements
that is closed under subsets and contains some `{v}`, and let `f` be an injective map of the
vertices that preserves `S`. The alternating sum of the traces of `f` on the reduced homology of `S`
is, up to the sign, the alternating sum of the traces on the augmented chains. -/
theorem sum_trace_redHom_map (hdown : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hfin : S.Finite) {N : ℕ}
    (hN : ∀ s ∈ S, s.card ≤ N) (hv : ∃ v, {v} ∈ S) :
    ∑ d ∈ range N, (-1 : k) ^ d * LinearMap.trace k (RedHom k S d) (RedHom.map hf hS d) =
      -∑ n ∈ range (N + 1), (-1 : k) ^ n * traceOn (chainMap k f)
        (Finsupp.supported k k (faces S n)) (chainMap_mem_supported hf hS n) := by
  have hfin' (n : ℕ) : (faces S n).Finite := hfin.subset fun s hs => hs.1
  -- the traces on the boundaries
  let b : ℕ → k := fun n => traceOn (chainMap k f)
    ((Finsupp.supported k k (faces S (n + 1))).map (bd k)) (chainMap_mem_map_bd hf hS _)
  have h₀ : traceOn (chainMap k f) (Finsupp.supported k k (faces S 0))
      (chainMap_mem_supported hf hS 0) = b 0 := by
    refine traceOn_congr _ (le_antisymm (fun c hc => ?_) ?_) _ _
    · obtain ⟨v, hv⟩ := hv
      have hbc : bd k c = 0 := by
        have hle : Finsupp.supported k k (faces S 0) ≤ LinearMap.ker (bd k) := by
          rw [Finsupp.supported_eq_span_single, Submodule.span_le]
          rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, bd_single_one, card_eq_zero.1 hs]
          simp [bdFace]
        exact hle hc
      exact acyc_zero k hv c hc hbc
    · rintro _ ⟨c, hc, rfl⟩
      exact supp_bd k hdown hc
  have key : ∀ n, ∑ i ∈ range (n + 1), (-1 : k) ^ i * traceOn (chainMap k f)
      (Finsupp.supported k k (faces S i)) (chainMap_mem_supported hf hS i) =
      (-1) ^ n * b n - ∑ d ∈ range n, (-1 : k) ^ d *
        LinearMap.trace k (RedHom k S d) (RedHom.map hf hS d) := by
    intro n
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ _ n, trace_supported_succ hf hS n (hfin' _),
        trace_cyclesOfCard_succ hf hS hdown n (hfin' _)]
      change _ + _ * (b (n + 1) + _ + b n) = _
      ring
  have hb : b N = 0 := by
    have hempty : faces S (N + 1) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun s hs => ?_
      have := hN s hs.1
      have := hs.2
      omega
    have hbot : (Finsupp.supported k k (faces S (N + 1))).map (bd k) = ⊥ := by
      rw [hempty, Finsupp.supported_empty, Submodule.map_bot]
    exact traceOn_eq_zero_of_eq_bot _ _ hbot
  rw [key N, hb]
  ring

end Trace

/-! ### The representation -/

section Rep

variable {k : Type*} {G : Type*} [Group G] [MulAction G ι] {S : Set (Finset ι)}

/-- **The action on the reduced homology.** A group that acts on the vertices and preserves the
family of faces `S` acts on the reduced homology `H̃_d(S; k)`. -/
def redHomRep (k : Type*) [CommRing k] (hS : ∀ (g : G), ∀ s ∈ S, s.image (g • ·) ∈ S) (d : ℕ) :
    Representation k G (RedHom k S d) where
  toFun g := RedHom.map (MulAction.injective g) (hS g) d
  map_one' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := homClass_surjective d x
    rw [RedHom.map_homClass]
    refine congrArg _ (Subtype.ext ?_)
    have h : ((1 : G) • · : ι → ι) = id := funext fun v => one_smul G v
    change chainMap k ((1 : G) • ·) (z : Finset ι →₀ k) = z
    rw [h, chainMap_id]
  map_mul' g g' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := homClass_surjective d x
    rw [mul_apply_eq_comp, RedHom.map_homClass, RedHom.map_homClass, RedHom.map_homClass]
    refine congrArg _ (Subtype.ext ?_)
    have h : ((g * g') • · : ι → ι) = (g • ·) ∘ (g' • ·) := funext fun v => mul_smul g g' v
    change chainMap k ((g * g') • ·) (z : Finset ι →₀ k) =
      chainMap k (g • ·) (chainMap k (g' • ·) (z : Finset ι →₀ k))
    rw [h, chainMap_comp]

theorem redHomRep_homClass [CommRing k] (hS : ∀ (g : G), ∀ s ∈ S, s.image (g • ·) ∈ S) {d : ℕ}
    (g : G) (z : cycles k S d) : redHomRep k hS d g (homClass k S d z) =
      homClass k S d ⟨chainMap k (g • ·) z,
        chainMap_mem_cycles (MulAction.injective g) (hS g) z.2⟩ := rfl

variable [Field k]

/-- **The character of the homology.** Let `K` be a finite complex with a vertex and with faces of
at most `N` vertices, and let the group `G` act on the vertices such that faces are mapped to faces.
Suppose that `g` fixes the vertices of every face that it maps to itself. Then the alternating sum
of the characters of `G` on the reduced homology groups takes at `g` the value `χ̃(K^g)`, where
`K^g` is the complex of the faces whose vertices are fixed by `g`. -/
theorem sum_character_redHomRep {K : PreAbstractSimplicialComplex ι}
    (hK : ∀ (g : G), ∀ s ∈ augFaces K, s.image (g • ·) ∈ augFaces K) (hfin : K.faces.Finite) {N : ℕ}
    (hN : ∀ s ∈ K, s.card ≤ N) (hne : K ≠ ⊥) (g : G)
    (hreg : ∀ s ∈ K, s.image (g • ·) = s → ∀ v ∈ s, g • v = v) :
    ∑ d ∈ range N, (-1 : k) ^ d * (redHomRep k hK d).character g =
      ((Nerve.fullSub K {v | g • v = v}).reducedEulerChar : k) := by
  have hfin' : (augFaces K).Finite :=
    ((Set.finite_singleton ∅).union hfin).subset fun _ h => h
  have hN' : ∀ s ∈ augFaces K, s.card ≤ N := by
    rintro s (rfl | hs)
    exacts [Nat.zero_le _, hN s hs]
  have hv : ∃ v, {v} ∈ augFaces K := by
    obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hne
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
    exact ⟨v, Or.inr ((K.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hv)
      (singleton_nonempty v))⟩
  have h := sum_trace_redHom_map (k := k) (MulAction.injective g) (hK g) augFaces_down hfin' hN' hv
  refine h.trans ?_
  have hset : {s ∈ augFaces K | ∀ v ∈ s, g • v = v} =
      augFaces (Nerve.fullSub K {v | g • v = v}) := by
    ext s
    constructor
    · rintro ⟨rfl | hs, h⟩
      exacts [Or.inl rfl, Or.inr ⟨hs, fun v hv => h v hv⟩]
    · rintro (rfl | hs)
      exacts [⟨Or.inl rfl, by simp⟩, ⟨Or.inr hs.1, fun v hv => hs.2 hv⟩]
  have hfix : (Nerve.fullSub K {v | g • v = v}).faces.Finite := hfin.subset fun _ hs => hs.1
  have hχ := neg_reducedEulerChar_eq_sum_ncard hfix (d := N) fun τ hτ =>
    (hN τ hτ.1).trans (Nat.le_succ N)
  have hlast : faces (augFaces (Nerve.fullSub K {v | g • v = v})) (N + 1) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun s hs => ?_
    have h₁ := hN' s (hset ▸ hs.1 : s ∈ {s ∈ augFaces K | ∀ v ∈ s, g • v = v}).1
    have h₂ := hs.2
    omega
  rw [sum_range_succ, hlast, Set.ncard_empty, Nat.cast_zero, mul_zero, add_zero] at hχ
  have hχ' := congrArg (Int.cast : ℤ → k) hχ
  push_cast at hχ'
  rw [neg_eq_iff_eq_neg.1 hχ']
  refine congrArg _ (sum_congr rfl fun n _ => ?_)
  rw [trace_chainMap_eq_ncard (MulAction.injective g) (hK g) (fun s hs h v hv => ?_) n
    (hfin'.subset fun s hs => hs.1), hset]
  rcases hs with rfl | hs
  exacts [(notMem_empty _ hv).elim, hreg s hs h v hv]

/-- **The character in the top degree.** Suppose in addition that the faces of `K` have at most
`d + 1` vertices and that the reduced homology vanishes in the degrees below `d`. Then the character
of the representation on `H̃_d(K; k)` takes at `g` the value `(-1) ^ d χ̃(K^g)`. -/
theorem character_redHomRep_of_isAcyclicBelow {K : PreAbstractSimplicialComplex ι}
    (hK : ∀ (g : G), ∀ s ∈ augFaces K, s.image (g • ·) ∈ augFaces K) (hfin : K.faces.Finite) {d : ℕ}
    (hN : ∀ s ∈ K, s.card ≤ d + 1) (h : IsAcyclicBelow k K (d + 1)) (g : G)
    (hreg : ∀ s ∈ K, s.image (g • ·) = s → ∀ v ∈ s, g • v = v) :
    (redHomRep k hK d).character g =
      (-1) ^ d * ((Nerve.fullSub K {v | g • v = v}).reducedEulerChar : k) := by
  have hne : K ≠ ⊥ := by
    rintro rfl
    obtain ⟨v, hv⟩ := (h.mono (Nat.le_add_left 1 d)).exists_mem
    exact hv
  rw [← sum_character_redHomRep hK hfin hN hne g hreg, sum_range_succ, sum_eq_zero, zero_add,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  intro j hj
  have : Subsingleton (RedHom k (augFaces K) j) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨⟨z, hz, hbz⟩, rfl⟩ := homClass_surjective j x
    obtain ⟨y, hy, hby⟩ := isAcyclicBelow_iff.1 h (j + 1) (by simpa using mem_range.1 hj) z hz hbz
    exact homClass_eq_zero_iff.2 ⟨y, hy, hby⟩
  rw [Representation.character, Subsingleton.elim (redHomRep k hK j g) 0, map_zero, mul_zero]

end Rep

end TopComb
