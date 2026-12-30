module

public import TopComb.BorelDiagonal.Gram.Marked
public import TopComb.Heawood.SkeletonComplexes
public import TopComb.Heawood.VanKampen.JoinBound

/-!
# The intersection form on the cycles of a complex

Let `K` be a simplicial complex, and let `a` be a homological `ℤ/2`-embedding of its `k`-skeleton in
a manifold `M` of dimension `2k`, where `k ≥ 1`. For two cycles `z` and `z'` of dimension `k` with
coefficients modulo two let `B(z, z') = Ω_M(a_*[z], a_*[z'])`, where `Ω_M` is the intersection form
on `H_k(M; ℤ/2)`. This is the form `TopComb.Heawood.VanKampen.cycleForm`.

* `cycleForm_comm`: the form `B` is symmetric.
* `rank_cycleForm_le`: the rank of `B` is at most the dimension of `H_k(M; ℤ/2)`.
* `cycleForm_eq_zero`: if every face of `z` is disjoint from every face of `z'`, then
  `B(z, z') = 0`. In particular, `B(∂A, ∂C) = 0` for disjoint faces `A` and `C` with `k + 2`
  vertices (`cycleForm_boundary_eq_zero`).
* `cycleForm_parity`: if `J` is a face of `K` with `2k + 3` vertices and `v ∈ J`, then the sum of
  `B(∂({v} ∪ A), ∂({v} ∪ C))` over the unordered partitions of `J ∖ {v}` in two sets `A` and `C`
  with `k + 1` elements is equal to one. The unordered partitions are represented by the sets `A`
  that contain a given element `b` of `J ∖ {v}`.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal TopComb.BorelDiagonal
open TopComb.BorelDiagonal.Gram (chainBd_sq complete_marked_C2)
open scoped BigOperators

namespace TopComb.Heawood.VanKampen

variable {V : Type} [DecidableEq V] {K L : PreAbstractSimplicialComplex V} {k : ℕ}
  {M : Type} [TopologicalSpace M] {a : ∀ q, Finset V → InvolutionDegree.Chain M q}

/-! ### Cycles and their images -/

/-- The cycles of dimension `k ≥ 1` of a simplicial complex, with coefficients modulo two. -/
def simplicialCycles (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Submodule (ZMod 2) (Finset V →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {s | s ∈ K.faces ∧ s.card = k + 1} ⊓ LinearMap.ker chainBd

/-- The image of a simplicial chain of dimension `k`. -/
def chainImage (a : ∀ q, Finset V → InvolutionDegree.Chain M q) (k : ℕ) :
    (Finset V →₀ ZMod 2) →ₗ[ZMod 2] InvolutionDegree.Chain M k :=
  Finsupp.linearCombination (ZMod 2) (a k)

omit [DecidableEq V] in
theorem chainImage_e (s : Finset V) : chainImage a k (e s) = a k s := by
  rw [chainImage, e, Finsupp.linearCombination_single, one_smul]

theorem bd_chainImage (ha : IsHomologicalEmbedding L k a) (q : ℕ) {z : Finset V →₀ ZMod 2}
    (hz : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {s | s ∈ L.faces ∧ s.card = q + 2}) :
    bd M q (chainImage a (q + 1) z) = chainImage a q (chainBd z) := by
  rw [show chainBd z = ∑ s ∈ z.support, z s • ∑ x ∈ s, e (s.erase x) from
    Finsupp.linearCombination_apply _ _, show chainImage a (q + 1) z =
      ∑ s ∈ z.support, z s • a (q + 1) s from Finsupp.linearCombination_apply _ _, map_sum, map_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨h1, h2⟩ := (Finsupp.mem_supported _ _).1 hz hs
  rw [map_smul, map_smul, ha.bd_eq q s h1 h2, map_sum]
  exact congrArg _ (sum_congr rfl fun x _ ↦ (chainImage_e (a := a) (s.erase x)).symm)

/-- The image of a cycle is a cycle. -/
theorem chainImage_isCyc (ha : IsHomologicalEmbedding L k a) {z : Finset V →₀ ZMod 2}
    (hz : z ∈ simplicialCycles L k) : IsCyc k (chainImage a k z) := by
  cases k with
  | zero => trivial
  | succ k =>
    change bd M k _ = 0
    rw [bd_chainImage ha k hz.1, LinearMap.mem_ker.1 hz.2, map_zero]

theorem exists_cycleClass (ha : IsHomologicalEmbedding L k a) :
    ∃ l : simplicialCycles L k →ₗ[ZMod 2] H M k,
      ∀ z : simplicialCycles L k, IsCls (chainImage a k z) (l z) := by
  choose c hc using fun z : simplicialCycles L k ↦ (chainImage_isCyc ha z.2).exists_isCls
  refine ⟨AddMonoidHom.toZModLinearMap 2
    { toFun := c
      map_zero' := (hc 0).unique ?_
      map_add' := fun z z' ↦ (hc (z + z')).unique ?_ }, hc⟩
  · rw [ZeroMemClass.coe_zero, map_zero]
    exact isCls_zero
  · rw [Submodule.coe_add, map_add]
    exact (hc z).add (hc z')

/-- The map `a_*` that sends a cycle of dimension `k` to the class of its image in
`H_k(M; ℤ/2)`. -/
def cycleClass (ha : IsHomologicalEmbedding L k a) : simplicialCycles L k →ₗ[ZMod 2] H M k :=
  (exists_cycleClass ha).choose

/-- The class `a_*[z]` is represented by the image of `z`. -/
theorem isCls_cycleClass (ha : IsHomologicalEmbedding L k a) (z : simplicialCycles L k) :
    IsCls (chainImage a k z) (cycleClass ha z) :=
  (exists_cycleClass ha).choose_spec z

/-- The bilinear form `B(z, z') = Ω_M(a_*[z], a_*[z'])` on the cycles of dimension `k`. -/
def cycleForm (ha : IsHomologicalEmbedding L k a) :
    simplicialCycles L k →ₗ[ZMod 2] simplicialCycles L k →ₗ[ZMod 2] ZMod 2 :=
  (intersectionForm M k).compl₁₂ (cycleClass ha) (cycleClass ha)

/-- The rank of the form `B` is at most the dimension of `H_k(M; ℤ/2)`. -/
theorem rank_cycleForm_le (ha : IsHomologicalEmbedding L k a) :
    LinearMap.rank (cycleForm ha) ≤ Module.rank (ZMod 2) (H M k) :=
  (LinearMap.rank_comp_le_right (cycleClass ha)
    ((LinearMap.lcomp (ZMod 2) (ZMod 2) (cycleClass ha)).comp (intersectionForm M k))).trans
    (LinearMap.rank_le_range _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [ChartedSpace E M] {f : ∀ q, EquivariantDiagonal.Cochain (M × M) q}

include E in
theorem cycleForm_eq (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (ha : IsHomologicalEmbedding L k a) (z z' : simplicialCycles L k) :
    cycleForm ha z z' = intersectionNumber (chainImage a k z) (chainImage a k z') :=
  intersectionForm_eq (EquivariantDiagonal.exists_isDiagonalCocycle (M := M) (E := E)
    (by omega) (by omega)) (isCls_cycleClass ha z) (isCls_cycleClass ha z')

include E in
/-- The form `B` is symmetric. -/
theorem cycleForm_comm (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (ha : IsHomologicalEmbedding L k a) (z z' : simplicialCycles L k) :
    cycleForm ha z z' = cycleForm ha z' z := by
  rw [cycleForm_eq hk hE, cycleForm_eq hk hE]
  obtain ⟨f, hf⟩ := exists_isEquivDiagonal (M := M) (m := k + k) E (by omega) (by omega)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  change ev _ _ = ev _ _
  rw [← hf.top_eq]
  exact ev_cross_comm rfl hf.equiv (chainImage_isCyc ha z.2) (chainImage_isCyc ha z'.2)

omit [T2Space M] [DecidableEq V] in
theorem ev_cross_chainImage {n : ℕ} (φ : EquivariantDiagonal.Cochain (M × M) n) (h : k + k = n)
    (z z' : Finset V →₀ ZMod 2) : ev φ (cross h (chainImage a k z) (chainImage a k z')) =
      ∑ s ∈ z.support, ∑ t ∈ z'.support, z s * z' t * ev φ (cross h (a k s) (a k t)) := by
  rw [chainImage, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, map_sum (cross h), LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [map_smul (cross h) (z s), LinearMap.smul_apply, map_smul _ (z' t), map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_assoc]

include E in
/-- If every face of the cycle `z` is disjoint from every face of the cycle `z'`, then
`Ω_M(a_*[z], a_*[z']) = 0`. -/
theorem cycleForm_eq_zero (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (ha : IsHomologicalEmbedding L k a) (z z' : simplicialCycles L k)
    (h : ∀ s ∈ z.1.support, ∀ t ∈ z'.1.support, Disjoint s t) : cycleForm ha z z' = 0 := by
  rw [cycleForm_eq hk hE, intersectionNumber, ev_cross_chainImage]
  refine sum_eq_zero fun s hs ↦ sum_eq_zero fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := (Finsupp.mem_supported _ _).1 z.2.1 hs
  obtain ⟨h3, h4⟩ := (Finsupp.mem_supported _ _).1 z'.2.1 ht
  exact mul_eq_zero_of_right _ (ha.intersection s h1 t h3 h2 h4 (h s hs t ht))

/-! ### Boundaries of simplices -/

theorem chainBd_e_mem {A : Finset V} (hA : A.card = k + 2) (h : ∀ x ∈ A, A.erase x ∈ L.faces) :
    chainBd (e A) ∈ simplicialCycles L k := by
  refine ⟨?_, LinearMap.mem_ker.2 (chainBd_sq _)⟩
  rw [chainBd_e]
  refine Submodule.sum_mem _ fun x hx ↦ Finsupp.single_mem_supported _ _ ⟨h x hx, ?_⟩
  rw [card_erase_of_mem hx, hA]
  rfl

theorem erase_mem_skeleton {A : Finset V} (hA : A ∈ K.faces) (hc : A.card = k + 2) {x : V}
    (hx : x ∈ A) : A.erase x ∈ (K.skeleton k).faces := by
  have h1 : (A.erase x).card = k + 1 := by
    rw [card_erase_of_mem hx, hc]
    rfl
  exact PreAbstractSimplicialComplex.mem_skeleton.2
    ⟨(K.isRelLowerSet_faces hA).2 (erase_subset _ _) (card_pos.1 (by omega)), h1.le⟩

open scoped Classical in
/-- The boundary of a face with `k + 2` vertices, as a cycle of the `k`-skeleton. It is defined to
be zero for the other sets of vertices. -/
def boundaryCycle (K : PreAbstractSimplicialComplex V) (k : ℕ) (A : Finset V) :
    simplicialCycles (K.skeleton k) k :=
  if h : A ∈ K.faces ∧ A.card = k + 2 then
    ⟨chainBd (e A), chainBd_e_mem h.2 fun _ hx ↦ erase_mem_skeleton h.1 h.2 hx⟩
  else 0

theorem coe_boundaryCycle {A : Finset V} (hA : A ∈ K.faces) (hc : A.card = k + 2) :
    (boundaryCycle K k A : Finset V →₀ ZMod 2) = chainBd (e A) := by
  rw [boundaryCycle, dite_eq_left ⟨hA, hc⟩]

theorem subset_of_mem_support {A s : Finset V} (h : s ∈ (chainBd (e A)).support) : s ⊆ A := by
  by_contra h1
  refine Finsupp.mem_support_iff.1 h ?_
  rw [chainBd_e, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun x _ ↦ Finsupp.single_eq_of_ne' ?_
  rintro rfl
  exact h1 (erase_subset _ _)

include E in
/-- If `A` and `C` are disjoint faces of `K` with `k + 2` vertices, then `B(∂A, ∂C) = 0`. -/
theorem cycleForm_boundary_eq_zero (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (ha : IsHomologicalEmbedding (K.skeleton k) k a) {A C : Finset V} (hA : A ∈ K.faces)
    (hC : C ∈ K.faces) (hAc : A.card = k + 2) (hCc : C.card = k + 2) (h : Disjoint A C) :
    cycleForm ha (boundaryCycle K k A) (boundaryCycle K k C) = 0 := by
  refine cycleForm_eq_zero hk hE ha _ _ fun s hs t ht ↦ ?_
  rw [coe_boundaryCycle hA hAc] at hs
  rw [coe_boundaryCycle hC hCc] at ht
  exact h.mono (subset_of_mem_support hs) (subset_of_mem_support ht)

omit [T2Space M] in
theorem linEval_gradedPart {W : Type} [DecidableEq W] {b : ∀ q, Finset W → Chain M q}
    {A C : Finset W} (hA : A.card = k + 2) (hC : C.card = k + 2) :
    linEval (gradedPart (2 * k) (pairValue f b) 0) (chainBd (e A)) (chainBd (e C)) =
      ev (f (k + k)) (EquivariantDiagonal.cross rfl (∑ x ∈ A, b k (A.erase x))
        (∑ y ∈ C, b k (C.erase y))) := by
  have h1 : ∀ x ∈ A, (A.erase x).card = k + 1 := fun x hx ↦ by
    rw [card_erase_of_mem hx, hA]
    rfl
  have h2 : ∀ x ∈ C, (C.erase x).card = k + 1 := fun x hx ↦ by
    rw [card_erase_of_mem hx, hC]
    rfl
  rw [chainBd_e, chainBd_e, map_sum (linEval _), LinearMap.sum_apply,
    map_sum (EquivariantDiagonal.cross _), LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [map_sum, map_sum, map_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [linEval_e, gradedPart, h1 x hx, h2 y hy, ite_eq_left (by omega),
    pairValue_eq (h1 x hx) (h2 y hy) rfl]

/-- A linear order on a finite type. -/
abbrev someOrder (W : Type) [Fintype W] : LinearOrder W :=
  LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective

omit [T2Space M] in
theorem complete_parity_aux {W : Type} [Fintype W] [LinearOrder W] (hk : 1 ≤ k)
    (hW : Fintype.card W = 2 * k + 3) {b : ∀ q, Finset W → Chain M q}
    (hf : IsEquivDiagonal (k + k) f)
    (hb : IsHomologicalEmbedding ((⊤ : PreAbstractSimplicialComplex W).skeleton k) k b) {v u : W}
    (huv : u ≠ v) :
    ∑ s ∈ (univ.powersetCard (k + 1)).filter (fun s : Finset W ↦ v ∉ s ∧ u ∈ s),
      ev (f (k + k)) (EquivariantDiagonal.cross rfl
        (∑ x ∈ insert v s, b k ((insert v s).erase x))
        (∑ y ∈ insert v (univ.erase v \ s), b k ((insert v (univ.erase v \ s)).erase y))) = 1 := by
  have hp : IsPairing (Gram.skeleton k) (2 * k) (pairValue f b) := by
    rw [two_mul]
    exact isPairing_of_embedding hf hb
      (fun _ hs ↦ (PreAbstractSimplicialComplex.mem_skeleton.1 hs).2)
      fun s hs hs' ↦ PreAbstractSimplicialComplex.mem_skeleton.2 ⟨hs', hs⟩
  have h1 := complete_marked_C2 v u k hk hW huv (T := Gram.skeleton k) LinearMap.id
    (fun _ _ ↦ rfl) (fun s hs ↦ Gram.chainGrade_e _ _ s hs rfl) (fun s _ t _ h s' hs' t' ht' ↦ by
      rw [LinearMap.id_apply, e, Finsupp.support_single _ one_ne_zero, mem_singleton]
        at hs' ht'
      rwa [hs', ht'])
    (fun w ↦ by
      rw [LinearMap.id_apply, e, Finsupp.support_single _ one_ne_zero]
      refine ⟨fun t ht ↦ by rw [mem_singleton.1 ht, card_singleton], ?_⟩
      rw [sum_singleton, Finsupp.single_eq_same])
    hp.partialLift hp.diagonalData
  refine Eq.trans (sum_congr (by ext; simp [Gram.fixedSize]) fun s hs ↦ ?_) h1
  obtain ⟨h2, h3, -⟩ := mem_filter.1 hs
  have h4 := (mem_powersetCard.1 h2).2
  refine (linEval_gradedPart ?_ ?_).symm
  · rw [card_insert_of_notMem h3, h4]
  · have h5 : s ⊆ univ.erase v := subset_erase.2 ⟨subset_univ s, h3⟩
    rw [card_insert_of_notMem (by simp), card_sdiff_of_subset h5, h4,
      card_erase_of_mem (mem_univ v), card_univ, hW]
    omega

omit [T2Space M] in
/-- The parity equation on a set of `2k + 3` vertices, for the values of an equivariant diagonal
cocycle. -/
theorem complete_parity {W : Type} [Fintype W] [inst : DecidableEq W] (hk : 1 ≤ k)
    (hW : Fintype.card W = 2 * k + 3) {b : ∀ q, Finset W → Chain M q}
    (hf : IsEquivDiagonal (k + k) f)
    (hb : IsHomologicalEmbedding ((⊤ : PreAbstractSimplicialComplex W).skeleton k) k b) {v u : W}
    (huv : u ≠ v) :
    ∑ s ∈ (univ.powersetCard (k + 1)).filter (fun s : Finset W ↦ v ∉ s ∧ u ∈ s),
      ev (f (k + k)) (EquivariantDiagonal.cross rfl
        (∑ x ∈ insert v s, b k ((insert v s).erase x))
        (∑ y ∈ insert v (univ.erase v \ s), b k ((insert v (univ.erase v \ s)).erase y))) = 1 := by
  obtain rfl : inst = (someOrder W).toDecidableEq := Subsingleton.elim _ _
  exact @complete_parity_aux k M _ f W _ (someOrder W) hk hW b hf hb v u huv

include E in
/-- **The parity property of the form `B`.** Let `J` be a face of `K` with `2k + 3` vertices, and
let `v ∈ J`. The sum of `B(∂({v} ∪ A), ∂({v} ∪ C))` over the unordered pairs `{A, C}` of disjoint
sets with `A ∪ C = J ∖ {v}` and `|A| = |C| = k + 1` is equal to one. Here `A` is the set of the pair
that contains the given element `b ≠ v` of `J`. -/
theorem cycleForm_parity (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (ha : IsHomologicalEmbedding (K.skeleton k) k a) {J : Finset V} (hJ : J ∈ K.faces)
    (hJc : J.card = 2 * k + 3) {v b : V} (hv : v ∈ J) (hb : b ∈ J) (hbv : b ≠ v) :
    ∑ A ∈ ((J.erase v).powersetCard (k + 1)).filter (b ∈ ·),
      cycleForm ha (boundaryCycle K k (insert v A))
        (boundaryCycle K k (insert v ((J.erase v) \ A))) = 1 := by
  obtain ⟨f, hf⟩ := exists_isEquivDiagonal (M := M) (m := k + k) E (by omega) (by omega)
  have hi := Subtype.val_injective (p := (· ∈ J))
  have h1 : IsHomologicalEmbedding ((⊤ : PreAbstractSimplicialComplex J).skeleton k) k
      fun q s ↦ a q (s.image Subtype.val) := by
    refine isHomologicalEmbedding_comap hi (fun s hs ↦ ?_) ha
    have hs := PreAbstractSimplicialComplex.mem_skeleton.1 hs
    have h2 : (s.image Subtype.val).Nonempty := hs.1.image _
    refine PreAbstractSimplicialComplex.mem_skeleton.2
      ⟨(K.isRelLowerSet_faces hJ).2 (fun x hx ↦ ?_) h2, ?_⟩
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact y.2
    · rw [card_image_of_injective _ hi]
      exact hs.2
  have h3 := complete_parity hk (by rw [Fintype.card_coe, hJc]) hf h1
    (v := ⟨v, hv⟩) (u := ⟨b, hb⟩) (fun h ↦ hbv (congrArg Subtype.val h))
  have h4 : ∀ A : Finset V, A ⊆ J → (A.subtype (· ∈ J)).image Subtype.val = A := fun A hA ↦ by
    ext x
    simp only [mem_image, mem_subtype, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hA h⟩⟩
  have h5 : ∀ s : Finset J, s.card = k + 2 → chainImage a k
      (boundaryCycle K k (s.image Subtype.val)) = ∑ x ∈ s, a k ((s.erase x).image Subtype.val) := by
    intro s hs
    have h6 : s.image Subtype.val ⊆ J := fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact y.2
    have h7 : (s.image Subtype.val).card = k + 2 := by rw [card_image_of_injective _ hi, hs]
    rw [coe_boundaryCycle ((K.isRelLowerSet_faces hJ).2 h6 (card_pos.1 (by omega))) h7, chainBd_e,
      map_sum, sum_image hi.injOn]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [chainImage_e, image_erase hi]
  rw [← h3]
  refine sum_nbij' (fun A ↦ A.subtype (· ∈ J)) (fun s ↦ s.image Subtype.val) (fun A hA ↦ ?_)
    (fun s hs ↦ ?_) (fun A hA ↦ ?_) (fun s _ ↦ ?_) (fun A hA ↦ ?_)
  · obtain ⟨h6, h7⟩ := mem_filter.1 hA
    obtain ⟨h8, h9⟩ := mem_powersetCard.1 h6
    have h10 := h8.trans (erase_subset _ _)
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, fun h ↦ ?_, mem_subtype.2 h7⟩
    · rw [← card_image_of_injective _ hi, h4 A h10, h9]
    · exact (mem_erase.1 (h8 (mem_subtype.1 h))).1 rfl
  · obtain ⟨h6, h7, h8⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun x hx ↦ ?_, ?_⟩, mem_image.2 ⟨_, h8, rfl⟩⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact mem_erase.2 ⟨fun h ↦ h7 (by convert hy; exact h.symm), y.2⟩
    · rw [card_image_of_injective _ hi, (mem_powersetCard.1 h6).2]
  · exact h4 A (((mem_powersetCard.1 (mem_filter.1 hA).1).1).trans (erase_subset _ _))
  · ext x
    simp only [mem_subtype, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩
  · obtain ⟨h6, h7⟩ := mem_filter.1 hA
    obtain ⟨h8, h9⟩ := mem_powersetCard.1 h6
    have h10 := h8.trans (erase_subset _ _)
    let s := A.subtype (· ∈ J)
    have hs : s.image Subtype.val = A := h4 A h10
    have hsc : s.card = k + 1 := by rw [← card_image_of_injective _ hi, hs, h9]
    have hvs : (⟨v, hv⟩ : J) ∉ s := fun h ↦ (mem_erase.1 (h8 (mem_subtype.1 h))).1 rfl
    have h11 : insert v A = (insert (⟨v, hv⟩ : J) s).image Subtype.val := by
      rw [image_insert, hs]
    have h12 : insert v (J.erase v \ A) =
        (insert (⟨v, hv⟩ : J) (univ.erase ⟨v, hv⟩ \ s)).image Subtype.val := by
      rw [image_insert, image_sdiff _ _ hi, hs, image_erase hi, univ_eq_attach, attach_image_val]
    have h13 : s ⊆ univ.erase (⟨v, hv⟩ : J) := subset_erase.2 ⟨subset_univ s, hvs⟩
    rw [cycleForm_eq hk hE, h11, h12, h5 _ (by rw [card_insert_of_notMem hvs, hsc]), h5 _ (by
      rw [card_insert_of_notMem (by simp), card_sdiff_of_subset h13, hsc,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, hJc]
      omega), intersectionNumber, ← hf.top_eq]

end TopComb.Heawood.VanKampen
