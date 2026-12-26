module

public import TopComb.LefschetzFixedPoint.FaceSign

/-!
# The Hopf trace formula for simplicial maps

Let `K` be a finite simplicial complex and `f` a map of its vertices that maps faces to faces; it
need not be injective. It acts on the reduced simplicial homology `H̃_d(K; k)` with coefficients in
a field `k`.

* `TopComb.SetChain.bd_chainMap_of_map`: the chain map of every vertex map commutes with the
  boundary. A face on which `f` is not injective is mapped to `0`.
* `TopComb.SetChain.RedHom.simplicialMap`: the map `H̃_d(S; R) → H̃_d(T; R)` of a vertex map. For
  injective vertex maps it is `TopComb.SetChain.RedHom.map`.
* `TopComb.sum_trace_simplicialMap`: **the Hopf trace formula**: the alternating sum of the traces
  of `f` on the reduced homology of `K` is `-1 + ∑ (-1)^{dim σ} ε(σ)`, where `σ` runs over the faces
  with `f(σ) = σ` and `ε(σ) = ±1` is the sign of the permutation of the vertices of `σ`.
* `TopComb.sum_trace_simplicialMap_eq_reducedEulerChar`: if `f` fixes the vertices of all faces with
  `f(σ) = σ`, the sum is the reduced Euler characteristic of the subcomplex of the faces with
  fixed vertices.

`TopComb.sum_trace_redHom_map` is the trace formula for injective vertex maps, in terms of the
traces on the chains.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, formulas (13.2) and (13.5).
-/

@[expose] public section

noncomputable section

open Finset Finsupp PreAbstractSimplicialComplex

namespace TopComb

/-! ### Chain maps of arbitrary vertex maps -/

namespace SetChain

variable {α β : Type*} [LinearOrder α] [LinearOrder β] (R : Type*) [CommRing R]

/-- The chain map of a vertex map commutes with the join with a vertex. -/
theorem chainMap_cone_of_map (f : α → β) (v : α) (c : Finset α →₀ R) :
    chainMap R f (cone R v c) = cone R (f v) (chainMap R f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, ← oriented_sort R s,
      ← oriented_cons, chainMap_oriented, chainMap_oriented, List.map_cons, oriented_cons]

/-- **The chain map of a vertex map commutes with the boundary.** The vertex map need not be
injective. -/
theorem bd_chainMap_of_map (f : α → β) (c : Finset α →₀ R) :
    bd R (chainMap R f c) = chainMap R f (bd R c) := by
  have key : ∀ l : List α, bd R (oriented R (l.map f)) = chainMap R f (bd R (oriented R l)) := by
    intro l
    induction l with
    | nil => simp [bd_single_one, bdFace]
    | cons v l ih =>
      rw [List.map_cons, oriented_cons, oriented_cons, bd_cone_eq, bd_cone_eq, map_sub,
        chainMap_cone_of_map, ← ih, chainMap_oriented]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, ← oriented_sort R s, ← key,
      chainMap_oriented]

variable {f : α → β} {S : Set (Finset α)} {T : Set (Finset β)}

/-- The chain map of a vertex map that maps the faces in `S` to faces in `T`. -/
theorem supp_chainMap_of_map (hST : ∀ s ∈ S, s.image f ∈ T) {m : ℕ} {c : Finset α →₀ R}
    (hc : supp R S m c) : supp R T m (chainMap R f c) := by
  change c ∈ Finsupp.supported R R (faces S m) at hc
  suffices h : Finsupp.supported R R (faces S m) ≤
      (Finsupp.supported R R (faces T m)).comap (chainMap R f) from h hc
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨s, ⟨hs, hm⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, chainMap_single, one_smul]
  by_cases hnd : ((s.sort (· ≤ ·)).map f).Nodup
  · have h₁ : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by
      ext x
      simp
    rw [oriented_eq_smul, h₁]
    refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported R _ ⟨hST s hs, ?_⟩)
    rw [← h₁, List.toFinset_card_of_nodup hnd, List.length_map, length_sort, hm]
  · rw [oriented_of_not_nodup R hnd]
    exact Submodule.zero_mem _

variable {R}

theorem chainMap_mem_cycles_of_map (hST : ∀ s ∈ S, s.image f ∈ T) {d : ℕ} {z : Finset α →₀ R}
    (hz : z ∈ cycles R S d) : chainMap R f z ∈ cycles R T d :=
  ⟨supp_chainMap_of_map R hST hz.1, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, bd_chainMap_of_map R, hz.2, map_zero]⟩

theorem boundaries_le_comap_of_map (hST : ∀ s ∈ S, s.image f ∈ T) (d : ℕ) :
    boundaries R S d ≤ (boundaries R T d).comap (chainMap R f) := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨chainMap R f c, supp_chainMap_of_map R hST hc, bd_chainMap_of_map R f c⟩

variable (R) in
/-- **The map on the reduced homology** `H̃_d(S; R) → H̃_d(T; R)` of a vertex map that maps the
faces in `S` to faces in `T`. The vertex map need not be injective. -/
def RedHom.simplicialMap (hST : ∀ s ∈ S, s.image f ∈ T) (d : ℕ) :
    RedHom R S d →ₗ[R] RedHom R T d :=
  ((boundaries R S d).mapQ (boundaries R T d) (chainMap R f)
    (boundaries_le_comap_of_map hST d)).restrict fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨chainMap R f z, chainMap_mem_cycles_of_map hST hz, rfl⟩

theorem RedHom.simplicialMap_homClass (hST : ∀ s ∈ S, s.image f ∈ T) {d : ℕ} (z : cycles R S d) :
    RedHom.simplicialMap R hST d (homClass R S d z) =
      homClass R T d ⟨chainMap R f z, chainMap_mem_cycles_of_map hST z.2⟩ := rfl

/-- For an injective vertex map this is the map `RedHom.map`. -/
theorem RedHom.simplicialMap_eq_map (hf : Function.Injective f) (hST : ∀ s ∈ S, s.image f ∈ T)
    (d : ℕ) : RedHom.simplicialMap R hST d = RedHom.map hf hST d := rfl

end SetChain

open SetChain

/-! ### The trace formula -/

section Trace

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {S : Set (Finset ι)} {f : ι → ι}
  (hS : ∀ s ∈ S, s.image f ∈ S)

include hS

private theorem chainMap_mem_supported_of_map (n : ℕ) : ∀ c ∈ Finsupp.supported k k (faces S n),
    chainMap k f c ∈ Finsupp.supported k k (faces S n) :=
  fun _ hc => supp_chainMap_of_map k hS hc

private theorem chainMap_mem_cyclesOfCard_of_map (n : ℕ) :
    ∀ c ∈ cyclesOfCard k S n, chainMap k f c ∈ cyclesOfCard k S n := fun c hc =>
  ⟨supp_chainMap_of_map k hS hc.1, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, bd_chainMap_of_map k, hc.2, map_zero]⟩

private theorem chainMap_mem_map_bd_of_map (n : ℕ) :
    ∀ c ∈ (Finsupp.supported k k (faces S n)).map (bd k),
      chainMap k f c ∈ (Finsupp.supported k k (faces S n)).map (bd k) := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨_, supp_chainMap_of_map k hS hc, bd_chainMap_of_map k f c⟩

private theorem trace_faces_succ (hdown : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hfin : S.Finite) (d : ℕ) :
    traceOn (chainMap k f) (Finsupp.supported k k (faces S (d + 1)))
        (chainMap_mem_supported_of_map hS _) =
      LinearMap.trace k (RedHom k S d) (RedHom.simplicialMap k hS d) +
        traceOn (chainMap k f) ((Finsupp.supported k k (faces S (d + 2))).map (bd k))
          (chainMap_mem_map_bd_of_map hS _) +
        traceOn (chainMap k f) ((Finsupp.supported k k (faces S (d + 1))).map (bd k))
          (chainMap_mem_map_bd_of_map hS _) := by
  have := (hfin.subset fun s (hs : s ∈ faces S (d + 1)) => hs.1).to_subtype
  have : FiniteDimensional k (Finsupp.supported k k (faces S (d + 1))) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have : FiniteDimensional k (cyclesOfCard k S (d + 1)) :=
    Submodule.finiteDimensional_of_le (inf_le_left :
      cyclesOfCard k S (d + 1) ≤ Finsupp.supported k k (faces S (d + 1)))
  have hle : (Finsupp.supported k k (faces S (d + 2))).map (bd k) ≤ cyclesOfCard k S (d + 1) := by
    rintro _ ⟨c, hc, rfl⟩
    exact bd_mem_cycles hdown hc
  rw [traceOn_eq_add_map (chainMap k f) (bd k) (bd_chainMap_of_map k f) _ _
    (chainMap_mem_cyclesOfCard_of_map hS _) (chainMap_mem_map_bd_of_map hS _)]
  have h : traceOn (chainMap k f) (cyclesOfCard k S (d + 1))
      (chainMap_mem_cyclesOfCard_of_map hS _) = _ :=
    traceOn_eq_add_of_surjective (chainMap k f) hle _ (chainMap_mem_map_bd_of_map hS _)
      (homClass k S d) (RedHom.simplicialMap k hS d) (homClass_surjective d)
      (fun x => homClass_eq_zero_iff) fun x => rfl
  exact congrArg (· + _) (h.trans (add_comm _ _))

/-- **The Hopf trace formula** for a family `S` of finite sets with at most `N` elements that is
closed under subsets and contains some `{v}`, and a map `f` of the vertices that maps the sets in
`S` to sets in `S`: the alternating sum of the traces of `f` on the reduced homology of `S` is the
sum of `(-1)^{|s| - 1} ε(s)` over the sets `s ∈ S` with `f(s) = s`, the empty set included, where
`ε(s)` is the sign of the permutation of `s` that is given by `f`. -/
theorem sum_trace_simplicialMap_eq_neg_sum (hdown : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hfin : S.Finite)
    {N : ℕ} (hN : ∀ s ∈ S, s.card ≤ N) (hv : ∃ v, {v} ∈ S) :
    ∑ d ∈ range N, (-1 : k) ^ d *
        LinearMap.trace k (RedHom k S d) (RedHom.simplicialMap k hS d) =
      -((∑ s ∈ hfin.toFinset, (-1) ^ s.card * faceSign f s : ℤ) : k) := by
  have hfin' (n : ℕ) : (faces S n).Finite := hfin.subset fun s hs => hs.1
  let t : ℕ → k := fun n => traceOn (chainMap k f) (Finsupp.supported k k (faces S n))
    (chainMap_mem_supported_of_map hS n)
  let b : ℕ → k := fun n => traceOn (chainMap k f)
    ((Finsupp.supported k k (faces S (n + 1))).map (bd k)) (chainMap_mem_map_bd_of_map hS _)
  -- the chains without vertices are boundaries
  have h₀ : t 0 = b 0 := by
    refine traceOn_congr _ (le_antisymm (fun c hc => ?_) ?_) _ _
    · obtain ⟨v, hv⟩ := hv
      have hle : Finsupp.supported k k (faces S 0) ≤ LinearMap.ker (bd k) := by
        rw [Finsupp.supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, bd_single_one, card_eq_zero.1 hs]
        simp [bdFace]
      exact acyc_zero k hv c hc (hle hc)
    · rintro _ ⟨c, hc, rfl⟩
      exact supp_bd k hdown hc
  have key : ∀ n, ∑ i ∈ range (n + 1), (-1 : k) ^ i * t i = (-1) ^ n * b n -
      ∑ d ∈ range n, (-1 : k) ^ d *
        LinearMap.trace k (RedHom k S d) (RedHom.simplicialMap k hS d) := by
    intro n
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      have h : t (n + 1) = _ + b (n + 1) + b n := trace_faces_succ hS hdown hfin n
      rw [sum_range_succ, ih, sum_range_succ _ n, h]
      ring
  have hb : b N = 0 := by
    have hempty : faces S (N + 1) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun s hs => ?_
      have := hN s hs.1
      have := hs.2
      omega
    refine traceOn_eq_zero_of_eq_bot _ _ ?_
    rw [hempty, Finsupp.supported_empty, Submodule.map_bot]
  have hsum : ∑ i ∈ range (N + 1), (-1 : k) ^ i * t i =
      ((∑ s ∈ hfin.toFinset, (-1) ^ s.card * faceSign f s : ℤ) : k) := by
    rw [← sum_fiberwise_of_maps_to (s := hfin.toFinset) (t := range (N + 1)) (g := card)
      fun s hs => mem_range.2 (Nat.lt_succ_of_le (hN s (hfin.mem_toFinset.1 hs))), Int.cast_sum]
    refine sum_congr rfl fun n _ => ?_
    have h : hfin.toFinset.filter (fun s => s.card = n) = (hfin' n).toFinset := by
      ext s
      simp [SetChain.faces]
    rw [show t n = _ from traceOn_chainMap_eq_sum_faceSign f (hfin' n) _, h, Finset.mul_sum,
      Int.cast_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [((hfin' n).mem_toFinset.1 hs).2]
    push_cast
    rfl
  rw [← hsum, key N, hb]
  ring

end Trace

/-! ### Simplicial complexes -/

section Complex

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {K : PreAbstractSimplicialComplex ι}
  {f : ι → ι}

omit [LinearOrder ι] in
theorem image_mem_augFaces [DecidableEq ι] (hf : ∀ s ∈ K, s.image f ∈ K) :
    ∀ s ∈ augFaces K, s.image f ∈ augFaces K := by
  rintro s (rfl | hs)
  exacts [Or.inl (image_empty _), Or.inr (hf s hs)]

/-- **The Hopf trace formula** (Björner, *Topological methods*, (13.2)). Let `K` be a finite
nonempty simplicial complex whose faces have at most `N` vertices, and let `f` be a map of the
vertices that maps faces to faces. Then

`∑_{d < N} (-1)^d tr (f | H̃_d(K; k)) = -1 + ∑_σ (-1)^{dim σ} ε(σ)`,

where the sum is over the faces with `f(σ) = σ` and `ε(σ)` is the sign of the permutation of the
vertices of `σ`. -/
theorem sum_trace_simplicialMap (hf : ∀ s ∈ K, s.image f ∈ K) (hfin : K.faces.Finite) {N : ℕ}
    (hN : ∀ s ∈ K, s.card ≤ N) (hne : K ≠ ⊥) :
    ∑ d ∈ range N, (-1 : k) ^ d * LinearMap.trace k (RedHom k (augFaces K) d)
        (RedHom.simplicialMap k (image_mem_augFaces hf) d) =
      ((-1 + ∑ᶠ s ∈ K.faces, (-1) ^ (s.card + 1) * faceSign f s : ℤ) : k) := by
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
  rw [sum_trace_simplicialMap_eq_neg_sum _ augFaces_down hfin' hN' hv, ← Int.cast_neg]
  congr 1
  have hempty : ∅ ∉ hfin.toFinset := fun h =>
    not_nonempty_empty (K.isRelLowerSet_faces (hfin.mem_toFinset.1 h)).1
  have h : hfin'.toFinset = insert ∅ hfin.toFinset := by
    ext s
    simp [augFaces, PreAbstractSimplicialComplex.mem_faces]
  rw [h, sum_insert hempty, finsum_mem_eq_finite_toFinset_sum _ hfin, faceSign_empty, card_empty,
    neg_add, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun s _ => by ring

omit [LinearOrder ι] in
/-- If `f` fixes the vertices of every face with `f(σ) = σ`, then the sum `∑ (-1)^{dim σ} ε(σ)` over
the faces with `f(σ) = σ` is the Euler characteristic of the subcomplex of the faces whose vertices
are fixed by `f`. -/
theorem finsum_faceSign_eq_eulerChar_fullSub [DecidableEq ι] (hfin : K.faces.Finite)
    (hreg : ∀ s ∈ K, s.image f = s → ∀ v ∈ s, f v = v) :
    ∑ᶠ s ∈ K.faces, (-1) ^ (s.card + 1) * faceSign f s =
      (Nerve.fullSub K {v | f v = v}).eulerChar := by
  have hfix : (Nerve.fullSub K {v | f v = v}).faces.Finite := hfin.subset fun _ hs => hs.1
  rw [eulerChar_eq_sum_toFinset hfix, finsum_mem_eq_finite_toFinset_sum _ hfin]
  symm
  refine sum_subset_zero_on_sdiff (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
  · exact hfin.mem_toFinset.2 (hfix.mem_toFinset.1 hs).1
  · rw [mem_sdiff, hfin.mem_toFinset, hfix.mem_toFinset] at hs
    rw [faceSign_of_image_ne fun h => hs.2 ⟨hs.1, fun v hv => hreg s hs.1 h v hv⟩, mul_zero]
  · rw [faceSign_of_forall_eq fun v hv => (hfix.mem_toFinset.1 hs).2 hv, mul_one]

/-- **The formula for maps that fix the vertices of the fixed faces** (Björner, *Topological
methods*, (13.5)). Suppose in addition that `f` fixes the vertices of every face with `f(σ) = σ`.
Then the alternating sum of the traces is the reduced Euler characteristic of the subcomplex of the
faces whose vertices are fixed by `f`. -/
theorem sum_trace_simplicialMap_eq_reducedEulerChar (hf : ∀ s ∈ K, s.image f ∈ K)
    (hfin : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K, s.card ≤ N) (hne : K ≠ ⊥)
    (hreg : ∀ s ∈ K, s.image f = s → ∀ v ∈ s, f v = v) :
    ∑ d ∈ range N, (-1 : k) ^ d * LinearMap.trace k (RedHom k (augFaces K) d)
        (RedHom.simplicialMap k (image_mem_augFaces hf) d) =
      ((Nerve.fullSub K {v | f v = v}).reducedEulerChar : k) := by
  rw [sum_trace_simplicialMap hf hfin hN hne, finsum_faceSign_eq_eulerChar_fullSub hfin hreg,
    reducedEulerChar_def, sub_eq_add_neg, add_comm]

end Complex

end TopComb
