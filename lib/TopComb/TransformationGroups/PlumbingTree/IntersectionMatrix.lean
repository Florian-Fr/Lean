module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TopComb.TransformationGroups.PlumbingTree.ClassesOfPairs
public import TopComb.TransformationGroups.PlumbingTree.EulerNumber

/-!
# The matrix of a plumbing along a tree

Let `P = P^{2n}(T)` be the plumbing along a finite tree `T`, `n = m + 1 ≥ 2`. The group
`Hⁿ(P, ∂P)` has the basis of the Thom classes `u_v` of the copies of the tangent disk bundle,
extended by zero, and `Hⁿ(P)` is the product of the groups `Hⁿ(E_v) = ℤ`. The matrix of
`Hⁿ(P, ∂P) → Hⁿ(P)` in these bases is `e 1 + c A` with the Euler number `e` of the tangent bundle of
`Sⁿ`, a sign `c`, and the adjacency matrix `A` of `T`. After changes of signs of the basis vectors
it is the matrix of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 271.

* `TopComb.GraphPlumbing.restrict_thomClass`: the matrix `e 1 + c A`.
* `TopComb.plumbingMatrix`: the matrix of p. 271.
* `TopComb.GraphPlumbing.exists_bases`: the matrix of `Hⁿ(P, ∂P) → Hⁿ(P)` is `plumbingMatrix`.

That the entries are the intersection numbers of the zero sections is not part of the statements:
the matrix is the one of the map `Hⁿ(P, ∂P) → Hⁿ(P)`, which Bredon uses on p. 270 to compute the
homology of the boundary.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Matrix

namespace TopComb

open TangentDisk

/-- **The intersection matrix of a plumbing along a tree** (Bredon, *Introduction to Compact
Transformation Groups*, p. 271), `n = m + 1`. For `n` even the entries are `2` on the diagonal, `1`
for the edges and `0` otherwise. For `n` odd the matrix is skew-symmetric, with the entry `1` in the
place `(v, w)` and `-1` in the place `(w, v)` for an edge with `v < w`, and `0` otherwise. -/
def plumbingMatrix {k : ℕ} (m : ℕ) (T : SimpleGraph (Fin k)) [DecidableRel T.Adj] :
    Matrix (Fin k) (Fin k) ℤ := fun v w =>
  if v = w then if Even (m + 1) then 2 else 0
  else if T.Adj v w then if Even (m + 1) ∨ v < w then 1 else -1 else 0

/-- **Signs on a tree**: every symmetric choice of signs for the edges of a finite tree is of the
form `d_v d_w` for signs `d_v` of the vertices. -/
theorem exists_signs {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (f : V → V → ℤ)
    (hf : ∀ v w, f v w = 1 ∨ f v w = -1) (hs : ∀ v w, T.Adj v w → f v w = f w v) :
    ∃ d : V → ℤ, (∀ v, d v = 1 ∨ d v = -1) ∧ ∀ v w, T.Adj v w → d v * d w = f v w := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  have key := isTree_induction hT r (P := fun W => ∃ d : V → ℤ, (∀ v, d v = 1 ∨ d v = -1) ∧
    ∀ v ∈ W, ∀ w ∈ W, T.Adj v w → d v * d w = f v w) ?_ ?_
  · obtain ⟨d, h₁, h₂⟩ := key
    exact ⟨d, h₁, fun v w => h₂ v (mem_univ v) w (mem_univ w)⟩
  · refine ⟨fun _ => 1, fun _ => .inl rfl, ?_⟩
    rintro _ rfl _ rfl h
    exact absurd h (T.irrefl)
  · rintro W v p hv hp hpv hW ⟨d, h₁, h₂⟩
    have hne {w : V} (hw : w ∈ W) : w ≠ v := fun h => hv (h ▸ hw)
    have hp' : d p * (f p v * d p) = f p v := by
      rcases h₁ p with h | h <;> rw [h] <;> ring
    refine ⟨Function.update d v (f p v * d p), fun w => ?_, ?_⟩
    · by_cases hw : w = v
      · rw [hw, Function.update_self]
        rcases hf p v with h | h <;> rcases h₁ p with h' | h' <;> simp [h, h']
      · rw [Function.update_of_ne hw]
        exact h₁ w
    · rintro a (rfl | ha) b (rfl | hb) hab
      · exact absurd hab T.irrefl
      · obtain rfl := hW b hb hab.symm
        rw [Function.update_self, Function.update_of_ne (hne hb), mul_comm, hp', hs _ _ hab]
      · obtain rfl := hW a ha hab
        rw [Function.update_self, Function.update_of_ne (hne ha), hp']
      · rw [Function.update_of_ne (hne ha), Function.update_of_ne (hne hb)]
        exact h₂ a ha b hb hab

variable {m k : ℕ} {T : SimpleGraph (Fin k)}

theorem bijective_pull_of_eq {X : Type} [TopologicalSpace X] {A B : Set X} (h : A = B) {i : ℕ}
    (h' : A ⊆ id ⁻¹' B) : Function.Bijective (pull continuous_id h' i) := by
  subst h
  exact (congrArg Function.Bijective (funext fun x => (pull_id h' x).symm)).mp Function.bijective_id

namespace GraphPlumbing

/-! ### The Thom classes and their restrictions -/

theorem boundary_subset (v : Fin k) : graphPlumbingBoundary m T ⊆ id ⁻¹' unitPart m T {v} :=
  unitPart_univ (m := m) (T := T) ▸ unitPart_anti (subset_univ _)

/-- **The Thom class `u_v` of the copy `v`**, extended by zero to a class of `Hⁿ(P, ∂P)`. -/
def thomClass (U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1)) (v : Fin k) :
    Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) (m + 1) :=
  pull continuous_id (boundary_subset v) (m + 1) (extendClass v U)

variable (m T) in
/-- **The map `Hⁿ(P, ∂P) → Hⁿ(P)`.** -/
def forget : Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) (m + 1) →ₗ[ℤ]
    Coh (GraphPlumbing m T) ∅ (m + 1) :=
  pull continuous_id (empty_subset _) (m + 1)

/-- **The cohomology of `(P, ∂P)`** for the plumbing along a tree, `n = m + 1 ≥ 2`: the classes
`u_v` are a basis of `Hⁿ(P, ∂P)`, `H²ⁿ(P, ∂P) = ℤ`, and the other groups vanish. -/
theorem boundary_classes (hT : T.IsTree) (hm : 1 ≤ m)
    {U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1)} (hU : IsGen U) :
    Function.Bijective (fun a : Fin k → ℤ => ∑ v, a v • thomClass (T := T) U v) ∧
    (∃ x : Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) (m + 1 + (m + 1)), IsGen x) ∧
    ∀ i, i ≠ m + 1 → i ≠ m + 1 + (m + 1) →
      Subsingleton (Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) i) := by
  have h := relative_classes hT hm hU
  have hs : graphPlumbingBoundary m T ⊆ id ⁻¹' unitPart m T univ := unitPart_univ.ge
  have hb (i : ℕ) := bijective_pull_of_eq (i := i) unitPart_univ.symm hs
  have hsum (a : Fin k → ℤ) : pull continuous_id hs (m + 1) (∑ v, a v • classIn univ U v) =
      ∑ v, a v • thomClass (T := T) U v := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_zsmul, classIn_of_mem U (mem_univ v)]
    exact congrArg (a v • ·)
      (pull_pull continuous_id continuous_id continuous_id (fun _ => rfl) _ _ _ _)
  refine ⟨⟨fun a b hab => ?_, fun x => ?_⟩, ?_, fun i hi hi' => ?_⟩
  · have h₁ : ∑ v, a v • classIn (T := T) univ U v = ∑ v, b v • classIn univ U v :=
      (hb _).1 ((hsum a).trans (hab.trans (hsum b).symm))
    refine funext fun v => sub_eq_zero.1 (h.indep (a - b) ?_ v (mem_univ v))
    rw [← sub_eq_zero.2 h₁, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => (sub_zsmul _ _ _).trans (sub_eq_add_neg _ _).symm
  · obtain ⟨y, rfl⟩ := (hb _).2 x
    obtain ⟨a, rfl⟩ := h.span y
    exact ⟨a, (hsum a).symm⟩
  · obtain ⟨x, hx⟩ := h.top
    exact ⟨_, hx.map (hb _)⟩
  · have := h.subsingleton i hi hi'
    exact (hb i).2.subsingleton

/-- **The restriction of a class on the plumbing disk of one copy to the other copy**, `n ≥ 2`: for
generators `U` of `Hⁿ(E, S)` and `V` of `Hⁿ(E)` it is `c V` with the same sign `c` for all pairs of
centres. -/
theorem exists_edge_sign (k : ℕ) (hm : 1 ≤ m) {U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1)}
    (hU : IsGen U) {V : Coh (TangentDisk (m + 1)) ∅ (m + 1)} (hV : IsGen V) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ v w : Fin k, collapse v (m + 1)
      (pull (continuous_nodeDisk w) (nodeDisk_preimage_unitSet w).ge (m + 1) U) = c • V := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, .inl rfl, fun v => v.elim0⟩
  let j : Fin k := ⟨0, hk⟩
  obtain ⟨c, hc, h⟩ := hV.exists_eq_smul
    ((hU.map (bijective_pull_nodeDisk j hm)).map (bijective_collapse j (Nat.succ_ne_zero m)))
  refine ⟨c, hc, fun v w => ?_⟩
  rw [collapse_eq_collapse v j, pull_nodeDisk_eq w j, h]

/-- **The matrix of a plumbing**, before the normalization of the signs: if `U|E = e V` and `c` is
the sign of `exists_edge_sign`, then the restriction of `u_v` to the copy `w` is `e V` for `v = w`,
`c V` for an edge `(v, w)`, and `0` otherwise. -/
theorem restrict_thomClass [DecidableRel T.Adj]
    {U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1)}
    {V : Coh (TangentDisk (m + 1)) ∅ (m + 1)} {e c : ℤ}
    (he : pull continuous_id (empty_subset _) (m + 1) U = e • V)
    (hc : ∀ v w : Fin k, collapse v (m + 1)
      (pull (continuous_nodeDisk w) (nodeDisk_preimage_unitSet w).ge (m + 1) U) = c • V)
    (v w : Fin k) : restrict m T (forget m T (thomClass U v)) w =
      (if v = w then e else if T.Adj v w then c else 0) • V := by
  have h₀ : restrict m T (forget m T (thomClass U v)) w =
      pull (A := ∅) (continuous_piece (T := T) w) (empty_subset _) (m + 1) (extendClass v U) := by
    rw [restrict_apply, forget, thomClass, pull_pull continuous_id continuous_id continuous_id
      (fun _ => rfl) _ _ (empty_subset _), pull_pull (continuous_piece w) continuous_id
        (continuous_piece w) (fun _ => rfl) _ _ (empty_subset _)]
  rw [h₀]
  by_cases hvw : v = w
  · subst hvw
    rw [ite_eq_left rfl, ← he]
    conv_rhs => rw [← pull_extendClass (T := T) v U]
    exact (pull_pull continuous_id (continuous_piece v) (continuous_piece v) (fun _ => rfl) _ _ _
      _).symm
  rw [ite_eq_right hvw]
  by_cases ha : T.Adj v w
  · rw [ite_eq_left ha, ← hc v w]
    have hr : range (outerDisk v) ⊆ piece w ⁻¹' unitPart m T {v} := by
      rw [range_outerDisk]
      exact fun q hq => (piece_mem_unitPart_singleton hvw).2 fun _ => hq
    have hsw : squareFront m ⊆
        (fun p => piece (T := T) w (nodeDisk v p)) ⁻¹' unitPart m T {v} :=
      (nodeDisk_preimage_range v).ge.trans (preimage_mono hr)
    have h₁ := collapse_eq v (pull (continuous_nodeDisk w) (nodeDisk_preimage_unitSet w).ge (m + 1)
      U) (pull (continuous_piece w) hr (m + 1) (extendClass v U)) (by
        rw [pull_pull (continuous_nodeDisk v) (continuous_piece w)
          ((continuous_piece w).comp (continuous_nodeDisk v)) (fun _ => rfl) _ _ hsw]
        conv_rhs => rw [← pull_extendClass (T := T) v U]
        rw [pull_pull (continuous_nodeDisk w) (continuous_piece v)
          ((continuous_piece v).comp (continuous_nodeDisk w)) (fun _ => rfl) _ _
            ((nodeDisk_preimage_unitSet w).ge.trans (preimage_mono (piece_preimage_unitPart v).ge))]
        have hx (p : PlumbingDisk m × PlumbingDisk m) :
            piece (T := T) v (nodeDisk w p.swap) = piece w (nodeDisk v p) :=
          piece_nodeChart ha p.2 p.1
        exact (pull_pull continuous_swap _ _ hx _ _ _ _).symm)
    rw [h₁]
    exact (pull_pull continuous_id (continuous_piece w) (continuous_piece w) (fun _ => rfl) _ _ _
      _).symm
  · rw [ite_eq_right ha, zero_zsmul]
    have h₁ : univ ⊆ piece w ⁻¹' unitPart m T {v} := fun q _ =>
      (piece_mem_unitPart_singleton hvw).2 fun h => absurd h ha
    exact pull_eq_zero (continuous_piece w) (empty_subset univ) rfl h₁ _

/-! ### Normalization of the signs -/

/-- **Normalization of the signs** of the matrix `e 1 + c A` of a tree, `e = ±(1 + (-1)ⁿ)`,
`c = ±1`: there are signs `α_v`, `β_w` such that `α_v β_w (e 1 + c A)_{vw}` is the matrix
`plumbingMatrix`. -/
theorem exists_normalizing_signs [DecidableRel T.Adj] (hT : T.IsTree) {e c : ℤ}
    (he : e.natAbs = if Even (m + 1) then 2 else 0) (hc : c = 1 ∨ c = -1) :
    ∃ α β : Fin k → ℤ, (∀ v, α v = 1 ∨ α v = -1) ∧ (∀ v, β v = 1 ∨ β v = -1) ∧ ∀ v w,
      α v * β w * (if v = w then e else if T.Adj v w then c else 0) = plumbingMatrix m T v w := by
  have hsq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by rcases hx with rfl | rfl <;> rfl
  have hmul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  by_cases hn : Even (m + 1)
  · rw [ite_eq_left hn] at he
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ e = 2 * s := by
      rcases Int.natAbs_eq e with h | h <;> rw [he] at h
      · exact ⟨1, .inl rfl, h⟩
      · exact ⟨-1, .inr rfl, h⟩
    obtain ⟨α, hα, h⟩ := exists_signs hT (fun _ _ => s * c) (fun _ _ => hmul hs hc) fun _ _ _ => rfl
    refine ⟨α, fun w => s * α w, hα, fun w => hmul hs (hα w), fun v w => ?_⟩
    rw [plumbingMatrix]
    by_cases hvw : v = w
    · subst hvw
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hn]
      linear_combination 2 * (s * s) * hsq (hα v) + 2 * hsq hs
    · rw [ite_eq_right hvw, ite_eq_right hvw]
      by_cases ha : T.Adj v w
      · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left (.inl hn)]
        linear_combination s * c * h v w ha + hsq (hmul hs hc)
      · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]
  · rw [ite_eq_right hn, Int.natAbs_eq_zero] at he
    subst he
    let σ (v w : Fin k) : ℤ := if v < w then 1 else -1
    have hσ (v w : Fin k) : σ v w = 1 ∨ σ v w = -1 := by
      by_cases h : v < w
      · exact .inl (ite_eq_left h)
      · exact .inr (ite_eq_right h)
    have hσ' {v w : Fin k} (h : v ≠ w) : σ w v = -σ v w := by
      rcases lt_or_gt_of_ne h with h | h
      · exact (ite_eq_right h.not_gt).trans (congrArg Neg.neg (ite_eq_left h).symm)
      · exact (ite_eq_left h).trans ((neg_neg _).symm.trans
          (congrArg Neg.neg (ite_eq_right h.not_gt).symm))
    obtain ⟨η, hη, h⟩ := exists_signs hT (fun _ _ => -1) (fun _ _ => .inr rfl) fun _ _ _ => rfl
    obtain ⟨α, hα, h'⟩ := exists_signs hT (fun v w => c * (η w * σ v w))
      (fun v w => hmul hc (hmul (hη w) (hσ v w))) fun v w ha => by
        rw [hσ' ha.ne]
        have : η w = -η v := by
          linear_combination η v * h v w ha - η w * hsq (hη v)
        rw [this]
        ring
    refine ⟨α, fun w => η w * α w, hα, fun w => hmul (hη w) (hα w), fun v w => ?_⟩
    rw [plumbingMatrix]
    by_cases hvw : v = w
    · rw [ite_eq_left hvw, ite_eq_left hvw, ite_eq_right hn, mul_zero]
    · rw [ite_eq_right hvw, ite_eq_right hvw]
      by_cases ha : T.Adj v w
      · rw [ite_eq_left ha, ite_eq_left ha]
        have h₁ : (if Even (m + 1) ∨ v < w then 1 else -1 : ℤ) = σ v w :=
          ite_congr (propext (or_iff_right hn)) (fun _ => rfl) fun _ => rfl
        rw [h₁]
        linear_combination η w * c * h' v w ha + σ v w * η w * η w * hsq hc +
          σ v w * hsq (hη w)
      · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]

/-- **The matrix of `Hⁿ(P, ∂P) → Hⁿ(P)`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 271) for the plumbing `P = P^{2n}(T)` along a tree, `n = m + 1 ≥ 2`. There are generators `U` of
`Hⁿ(E, S)` and `V` of `Hⁿ(E)`, signs `α_v`, `β_w`, and isomorphisms `Φ : ℤᵏ ≅ Hⁿ(P, ∂P)`,
`Ψ : ℤᵏ ≅ Hⁿ(P)` such that `Φ` sends the `v`-th basis vector to `α_v u_v`, the class `Ψ b` restricts
to `β_w b_w V` on the copy `w`, and `Φ a` goes to `Ψ (a N)`, where `N` is `plumbingMatrix`. -/
theorem exists_bases [DecidableRel T.Adj] (hT : T.IsTree) (hm : 1 ≤ m) :
    ∃ (U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1)) (V : Coh (TangentDisk (m + 1)) ∅ (m + 1))
      (α β : Fin k → ℤ)
      (Φ : (Fin k → ℤ) ≃+ Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) (m + 1))
      (Ψ : (Fin k → ℤ) ≃+ Coh (GraphPlumbing m T) ∅ (m + 1)),
      IsGen U ∧ IsGen V ∧ (∀ v, α v = 1 ∨ α v = -1) ∧ (∀ v, β v = 1 ∨ β v = -1) ∧
      (∀ a, Φ a = ∑ v, (a v * α v) • thomClass U v) ∧
      (∀ b w, restrict m T (Ψ b) w = (b w * β w) • V) ∧
      ∀ a, forget m T (Φ a) = Ψ (a ᵥ* plumbingMatrix m T) := by
  obtain ⟨U, hU⟩ := exists_isGen_unit (m := m) hm
  obtain ⟨V, hV⟩ := exists_isGen_bundle m
  obtain ⟨e, he⟩ := hV.2 (pull continuous_id (empty_subset _) (m + 1) U)
  obtain ⟨c, hc, hc'⟩ := exists_edge_sign k hm hU hV
  obtain ⟨α, β, hα, hβ, hN⟩ := exists_normalizing_signs (m := m) hT
    (euler_eq hm hU hV he.symm) hc
  have hsq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by rcases hx with rfl | rfl <;> rfl
  have hsgn {γ : Fin k → ℤ} (hγ : ∀ v, γ v = 1 ∨ γ v = -1) :
      Function.Bijective fun a : Fin k → ℤ => a * γ := by
    have h : Function.Involutive fun a : Fin k → ℤ => a * γ := fun a => funext fun v => by
      change a v * γ v * γ v = a v
      rw [mul_assoc, hsq (hγ v), mul_one]
    exact h.bijective
  let φ : (Fin k → ℤ) →+ Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) (m + 1) :=
    AddMonoidHom.mk' (fun a => ∑ v, (a v * α v) • thomClass U v) fun a b => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← add_zsmul, ← add_mul]
      rfl
  have hφ : Function.Bijective φ := (boundary_classes hT hm hU).1.comp (hsgn hα)
  let ψ : (Fin k → ℤ) →+ (Fin k → Coh (TangentDisk (m + 1)) ∅ (m + 1)) :=
    AddMonoidHom.mk' (fun b w => (b w * β w) • V) fun a b => funext fun w => by
      change ((a w + b w) * β w) • V = (a w * β w) • V + (b w * β w) • V
      rw [← add_zsmul, ← add_mul]
  have hψ : Function.Bijective ψ :=
    (Function.Bijective.piMap fun _ => hV).comp (hsgn hβ)
  let R := AddEquiv.ofBijective (restrict m T) (bijective_restrict hT)
  let Ψ := (AddEquiv.ofBijective ψ hψ).trans R.symm
  have hΨ (b : Fin k → ℤ) : restrict m T (Ψ b) = ψ b := R.apply_symm_apply (ψ b)
  refine ⟨U, V, α, β, AddEquiv.ofBijective φ hφ, Ψ, hU, hV, hα, hβ, fun a => rfl,
    fun b w => congrFun (hΨ b) w, fun a => ?_⟩
  refine (bijective_restrict hT).1 (funext fun w => (Eq.trans ?_ (congrFun (hΨ _) w).symm))
  change restrict m T (forget m T (∑ v, (a v * α v) • thomClass U v)) w =
    ((a ᵥ* plumbingMatrix m T) w * β w) • V
  rw [map_sum, map_sum, Finset.sum_apply, vecMul, dotProduct, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (map_sum (zmultiplesHom _ V) _ _).symm
  change _ = (a v * plumbingMatrix m T v w * β w) • V
  rw [map_zsmul, map_zsmul, Pi.smul_apply, restrict_thomClass he.symm hc' v w, ← hN v w,
    ← mul_zsmul]
  congr 1
  linear_combination -(a v * α v * (if v = w then e else if T.Adj v w then c else 0)) * hsq (hβ w)

end GraphPlumbing

end TopComb
