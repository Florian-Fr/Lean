module

public import TopComb.GCW.Lifting
public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.Cube.Radius
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.Extension.Basic

/-!
# Pairs homeomorphic to `(Dⁿ, S^{n-1})` and connected maps

A map `f : Y → Z` is `n`-connected if and only if it has the disk lifting property
(`TopComb.HasDiskLifting`) in all dimensions `q ≤ n`
(`TopComb.isNConnected_iff_hasDiskLifting`): one direction is
`ContinuousMap.IsNConnected.hasDiskLifting`, the other is proved here.

For maps on products of cubes it is convenient to use the lifting property for any pair `(P, B)`
homeomorphic to `(Dⁿ, S^{n-1})` (`TopComb.IsDiskPair`): the cube `Iᴺ` with its boundary, the
interval with its end points, and products `(P × P', B × P' ∪ P × B')`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

/-- The pair `(P, B)` is homeomorphic to `(Dⁿ, S^{n-1})`. -/
def IsDiskPair {P : Type*} [TopologicalSpace P] (B : Set P) (n : ℕ) : Prop :=
  ∃ e : P ≃ₜ CubeDisk n, ∀ x, e x ∈ CubeDisk.boundary n ↔ x ∈ B

namespace IsDiskPair

variable {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] {B : Set P} {B' : Set P'}
  {n m : ℕ}

theorem of_homeomorph (h : IsDiskPair B n) (e : P' ≃ₜ P) (he : ∀ x, e x ∈ B ↔ x ∈ B') :
    IsDiskPair B' n := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨e.trans φ, fun x ↦ (hφ _).trans (he x)⟩

theorem cubeDisk (n : ℕ) : IsDiskPair (CubeDisk.boundary n) n :=
  ⟨Homeomorph.refl _, fun _ ↦ Iff.rfl⟩

/-- The cube `Iⁿ` with its boundary. -/
theorem cube (n : ℕ) : IsDiskPair (Cube.boundary (Fin n)) n :=
  ⟨cubeHomeomorphClosedBall (Fin n), fun y ↦ norm_cubeHomeomorphClosedBall_eq_one_iff y⟩

/-- The interval with its end points. -/
theorem interval : IsDiskPair ({0, 1} : Set I) 1 := by
  refine (cube 1).of_homeomorph (Homeomorph.funUnique (Fin 1) I).symm fun t ↦ ?_
  exact Cube.boundary_fin_one_iff

/-- The product of two disk pairs. -/
theorem prod (h : IsDiskPair B n) (h' : IsDiskPair B' m) :
    IsDiskPair {p : P × P' | p.1 ∈ B ∨ p.2 ∈ B'} (n + m) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine (cube (n + m)).of_homeomorph (((e.trans (cubeHomeomorphClosedBall (Fin n)).symm).prodCongr
    (e'.trans (cubeHomeomorphClosedBall (Fin m)).symm)).trans (Fin.appendHomeomorph n m))
    fun p ↦ ?_
  refine Cube.append_mem_boundary_iff.trans (or_congr ?_ ?_)
  · rw [← norm_cubeHomeomorphClosedBall_eq_one_iff, ← he]
    change ‖((cubeHomeomorphClosedBall (Fin n) ((cubeHomeomorphClosedBall (Fin n)).symm
      (e p.1)) : CubeDisk n) : Fin n → ℝ)‖ = 1 ↔ _
    rw [Homeomorph.apply_symm_apply]
    rfl
  · rw [← norm_cubeHomeomorphClosedBall_eq_one_iff, ← he']
    change ‖((cubeHomeomorphClosedBall (Fin m) ((cubeHomeomorphClosedBall (Fin m)).symm
      (e' p.2)) : CubeDisk m) : Fin m → ℝ)‖ = 1 ↔ _
    rw [Homeomorph.apply_symm_apply]
    rfl

theorem isClosed (h : IsDiskPair B n) : IsClosed B := by
  obtain ⟨e, he⟩ := h
  have : B = e ⁻¹' CubeDisk.boundary n := by
    ext x
    exact (he x).symm
  rw [this]
  exact (CubeDisk.isClosed_boundary n).preimage e.continuous

/-- The boundary of a disk pair has the homotopy extension property, for targets in any
universe. -/
theorem exists_homotopy_extension (h : IsDiskPair B n) {Y : Type*} [TopologicalSpace Y]
    (f : C(P, Y)) (H : C(I × B, Y)) (hH : ∀ a : B, H (0, a) = f a) :
    ∃ G : C(I × P, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : B), G (t, a) = H (t, a) := by
  obtain ⟨e, he⟩ := h
  have hmem : ∀ x : CubeDisk.boundary n, e.symm x ∈ B := fun x ↦ by
    rw [← he, e.apply_symm_apply]
    exact x.2
  obtain ⟨G, hG0, hG⟩ := (hasHomotopyExtensionProperty_cubeDisk_boundary n
    ).exists_extension_of_isClosed (CubeDisk.isClosed_boundary n) (f.comp (e.symm : C(_, _)))
    ⟨fun p ↦ H (p.1, ⟨e.symm p.2, hmem p.2⟩), by fun_prop⟩ (fun a ↦ hH _)
  refine ⟨G.comp ((ContinuousMap.id I).prodMap (e : C(_, _))), fun x ↦ ?_, fun t a ↦ ?_⟩
  · change G (0, e x) = f x
    rw [hG0]
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  · change G (t, e a) = H (t, a)
    refine (hG t ⟨e a, (he a).2 a.2⟩).trans ?_
    change H (t, ⟨e.symm (e a), _⟩) = H (t, a)
    congr 2
    exact Subtype.ext (e.symm_apply_apply a)

end IsDiskPair

section Lifting

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : C(Y, Z)}

/-- The disk lifting property for a pair homeomorphic to `(Dⁿ, S^{n-1})`. -/
theorem HasDiskLifting.exists_lift_pair {n : ℕ} (hf : HasDiskLifting f n) {P : Type*}
    [TopologicalSpace P] {B : Set P} (hP : IsDiskPair B n) (a : C(B, Y)) (b : C(P, Z))
    (hab : ∀ x : B, b x = f (a x)) :
    ∃ a' : C(P, Y), (∀ x : B, a' x = a x) ∧
      ∃ L : C(I × P, Z), (∀ x, L (0, x) = b x) ∧ (∀ x, L (1, x) = f (a' x)) ∧
        ∀ t (x : B), L (t, x) = b x := by
  obtain ⟨e, he⟩ := hP
  have hmem : ∀ x : CubeDisk.boundary n, e.symm x ∈ B := fun x ↦ by
    rw [← he, e.apply_symm_apply]
    exact x.2
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hf ⟨fun x ↦ a ⟨e.symm x, hmem x⟩, by fun_prop⟩
    (b.comp (e.symm : C(CubeDisk n, P))) (fun x ↦ hab ⟨e.symm x, hmem x⟩)
  refine ⟨a'.comp (e : C(_, _)), fun x ↦ ?_, L.comp ((ContinuousMap.id I).prodMap (e : C(_, _))),
    fun x ↦ ?_, fun x ↦ hL1 (e x), fun t x ↦ ?_⟩
  · refine (ha' ⟨e x, (he x).2 x.2⟩).trans ?_
    change a ⟨e.symm (e x), _⟩ = a x
    congr 1
    exact Subtype.ext (e.symm_apply_apply x)
  · refine (hL0 (e x)).trans ?_
    change b (e.symm (e x)) = b x
    rw [e.symm_apply_apply]
  · refine (hLs t ⟨e x, (he x).2 x.2⟩).trans ?_
    change b (e.symm (e x)) = b x
    rw [e.symm_apply_apply]

/-- The disk lifting property can be tested on any pair homeomorphic to `(Dⁿ, S^{n-1})`. -/
theorem HasDiskLifting.of_pair {n : ℕ} {P : Type*} [TopologicalSpace P] {B : Set P}
    (hP : IsDiskPair B n) (h : ∀ (a : C(B, Y)) (b : C(P, Z)), (∀ x : B, b x = f (a x)) →
      ∃ a' : C(P, Y), (∀ x : B, a' x = a x) ∧
        ∃ L : C(I × P, Z), (∀ x, L (0, x) = b x) ∧ (∀ x, L (1, x) = f (a' x)) ∧
          ∀ t (x : B), L (t, x) = b x) : HasDiskLifting f n := by
  obtain ⟨e, he⟩ := hP
  intro a b hab
  have hmem : ∀ x : CubeDisk.boundary n, e.symm x ∈ B := fun x ↦ by
    rw [← he, e.apply_symm_apply]
    exact x.2
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := h ⟨fun x ↦ a ⟨e x, (he x).2 x.2⟩, by fun_prop⟩
    (b.comp (e : C(P, CubeDisk n))) (fun x ↦ hab ⟨e x, (he x).2 x.2⟩)
  refine ⟨a'.comp (e.symm : C(_, _)), fun x ↦ ?_,
    L.comp ((ContinuousMap.id I).prodMap (e.symm : C(_, _))), fun x ↦ ?_,
    fun x ↦ hL1 (e.symm x), fun t x ↦ ?_⟩
  · refine (ha' ⟨e.symm x, hmem x⟩).trans ?_
    change a ⟨e (e.symm x), _⟩ = a x
    congr 1
    exact Subtype.ext (e.apply_symm_apply x)
  · refine (hL0 (e.symm x)).trans ?_
    change b (e (e.symm x)) = b x
    rw [e.apply_symm_apply]
  · refine (hLs t ⟨e.symm x, hmem x⟩).trans ?_
    change b (e (e.symm x)) = b x
    rw [e.apply_symm_apply]

/-- **Cancellation.** If `g ∘ f` has the disk lifting property in dimension `q` and `g` has it in
dimension `q + 1`, then `f` has it in dimension `q`. -/
theorem HasDiskLifting.of_comp {W : Type*} [TopologicalSpace W] {g : C(Z, W)} {q : ℕ}
    (hgf : HasDiskLifting (g.comp f) q) (hg : HasDiskLifting g (q + 1)) :
    HasDiskLifting f q := by
  classical
  intro a b hab
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hgf a (g.comp b) fun x ↦ congrArg g (hab x)
  set B : Set (I × CubeDisk q) := {w | w.1 ∈ ({0, 1} : Set I) ∨ w.2 ∈ CubeDisk.boundary q}
    with hB
  let k : I × CubeDisk q → Z := fun w ↦ if w.1 = 1 then f (a' w.2) else b w.2
  have hk : ContinuousOn k B := by
    have hcov : B = {w | w.1 = 1} ∪ {w | w.1 = 0 ∨ w.2 ∈ CubeDisk.boundary q} := by
      ext w
      simp only [hB, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, mem_union]
      tauto
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq continuous_fst continuous_const)
      ((isClosed_eq continuous_fst continuous_const).union
        ((CubeDisk.isClosed_boundary q).preimage continuous_snd))
    · exact (f.continuous.comp (a'.continuous.comp continuous_snd)).continuousOn.congr
        fun w hw ↦ ite_eq_left hw
    · refine (b.continuous.comp continuous_snd).continuousOn.congr fun w hw ↦ ?_
      simp only [k]
      split_ifs with h1
      · rcases hw with h0 | hb
        · exact absurd (h1.symm.trans h0) one_ne_zero
        · rw [ha' ⟨w.2, hb⟩, ← hab ⟨w.2, hb⟩]
          rfl
      · rfl
  have hkL : ∀ w ∈ B, L w = g (k w) := by
    rintro ⟨t, x⟩ hw
    simp only [k]
    split_ifs with h1
    · subst h1
      exact hL1 x
    · rcases hw with (h0 | h1') | hb
      · obtain rfl : t = 0 := h0
        exact hL0 x
      · exact (h1 h1').elim
      · exact hLs t ⟨x, hb⟩
  obtain ⟨M, hM, -⟩ := (Nat.add_comm 1 q ▸ hg : HasDiskLifting g (1 + q)).exists_lift_pair
    (IsDiskPair.interval.prod (IsDiskPair.cubeDisk q)) ⟨fun w ↦ k w, hk.domRestrict⟩ L
    fun w ↦ hkL w w.2
  refine ⟨a', ha', M, fun x ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_⟩
  · exact (hM ⟨(0, x), .inl (.inl rfl)⟩).trans (ite_eq_right zero_ne_one)
  · exact (hM ⟨(1, x), .inl (.inr rfl)⟩).trans (ite_eq_left rfl)
  · refine (hM ⟨(t, x), .inr x.2⟩).trans ?_
    change (if t = 1 then f (a' x) else b x) = b x
    split_ifs
    · rw [ha' x, hab x]
    · rfl

/-- **Connected maps and disk lifting.** A map with the disk lifting property in all dimensions
`q ≤ n` is `n`-connected. -/
theorem isNConnected_of_hasDiskLifting {n : ℕ} (h : ∀ q ≤ n, HasDiskLifting f q) :
    f.IsNConnected n where
  exists_joined z := by
    have hb : ∀ x : CubeDisk.boundary 0, False := fun x ↦ by
      have := x.2
      simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at this
    obtain ⟨a', -, L, hL0, hL1, -⟩ := h 0 (Nat.zero_le _)
      ⟨fun x ↦ (hb x).elim, continuous_iff_continuousAt.2 fun x ↦ (hb x).elim⟩
      (ContinuousMap.const _ z) fun x ↦ (hb x).elim
    refine ⟨a' (CubeDisk.center 0), Joined.symm ⟨⟨⟨fun t ↦ L (t, CubeDisk.center 0),
      by fun_prop⟩, ?_, ?_⟩⟩⟩
    · exact hL0 _
    · exact hL1 _
  injective k hk x := by
    intro u v huv
    induction u using Quotient.inductionOn with | _ p => ?_
    induction v using Quotient.inductionOn with | _ p' => ?_
    refine Quotient.sound ?_
    obtain ⟨H⟩ : (GenLoop.map f rfl p).1.HomotopicRel (GenLoop.map f rfl p').1
      (Cube.boundary (Fin k)) := Quotient.exact huv
    classical
    set B : Set (I × (Fin k → I)) := {w | w.1 ∈ ({0, 1} : Set I) ∨ w.2 ∈ Cube.boundary (Fin k)}
      with hB
    have hcl0 : IsClosed {w : I × (Fin k → I) | w.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    have hcl1 : IsClosed {w : I × (Fin k → I) | w.1 = 1} :=
      isClosed_eq continuous_fst continuous_const
    have hclb : IsClosed {w : I × (Fin k → I) | w.2 ∈ Cube.boundary (Fin k)} :=
      (Cube.isClosed_boundary).preimage continuous_snd
    let g : I × (Fin k → I) → Y := fun w ↦
      if w.1 = 0 then p w.2 else if w.1 = 1 then p' w.2 else x
    have hg : ContinuousOn g B := by
      have hcov : B = {w | w.1 = 0} ∪ ({w | w.1 = 1} ∪ {w | w.2 ∈ Cube.boundary (Fin k)}) := by
        ext w
        simp only [hB, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, mem_union]
        tauto
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hclb)
        hcl0 (hcl1.union hclb)
      · exact (p.1.continuous.comp continuous_snd).continuousOn.congr fun w hw ↦ ite_eq_left hw
      · refine (p'.1.continuous.comp continuous_snd).continuousOn.congr fun w (hw : w.1 = 1) ↦ ?_
        simp only [g, hw, one_ne_zero, ite_false, ite_true]
        rfl
      · refine (continuousOn_const (c := x)).congr fun w hw ↦ ?_
        simp only [g]
        split_ifs
        · exact p.2 _ hw
        · exact p'.2 _ hw
        · rfl
    have hgH : ∀ w ∈ B, H w = f (g w) := by
      rintro ⟨t, y⟩ hw
      have hHb : ∀ y ∈ Cube.boundary (Fin k), H (t, y) = f x := fun y hy ↦
        (H.eq_fst t hy).trans ((GenLoop.map_apply f rfl p y).trans (congrArg f (p.2 y hy)))
      simp only [g]
      split_ifs with h0 h1
      · subst h0
        exact (H.apply_zero y).trans (GenLoop.map_apply f rfl p y)
      · subst h1
        exact (H.apply_one y).trans (GenLoop.map_apply f rfl p' y)
      · rcases hw with (hw | hw) | hw
        exacts [(h0 hw).elim, (h1 hw).elim, hHb y hw]
    obtain ⟨a', ha', -⟩ := (h (1 + k) (by omega)).exists_lift_pair
      (IsDiskPair.interval.prod (IsDiskPair.cube k)) ⟨fun w ↦ g w, hg.domRestrict⟩
      ⟨H, H.continuous⟩ (fun w ↦ hgH w w.2)
    refine ⟨⟨⟨a', fun y ↦ ?_, fun y ↦ ?_⟩, fun t y hy ↦ ?_⟩⟩
    · exact (ha' ⟨(0, y), .inl (.inl rfl)⟩).trans (ite_eq_left rfl)
    · refine (ha' ⟨(1, y), .inl (.inr rfl)⟩).trans ?_
      change (if (1 : I) = 0 then p y else if (1 : I) = 1 then p' y else x) = p' y
      rw [ite_eq_right one_ne_zero, ite_eq_left rfl]
    · refine (ha' ⟨(t, y), .inr hy⟩).trans ?_
      have : g (t, y) = x := by
        simp only [g]
        split_ifs
        exacts [p.2 _ hy, p'.2 _ hy, rfl]
      exact this.trans (p.2 _ hy).symm
  surjective k hk x := by
    intro u
    induction u using Quotient.inductionOn with | _ p => ?_
    obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := (h k hk).exists_lift_pair (IsDiskPair.cube k)
      (ContinuousMap.const _ x) p.1 (fun y ↦ p.2 y y.2)
    refine ⟨Quotient.mk _ ⟨a', fun y hy ↦ ha' ⟨y, hy⟩⟩, Quotient.sound ?_⟩
    refine ContinuousMap.HomotopicRel.symm ⟨⟨⟨L, hL0, fun y ↦ (hL1 y).trans
      (GenLoop.map_apply f rfl ⟨a', _⟩ y).symm⟩, fun t y hy ↦ hLs t ⟨y, hy⟩⟩⟩

/-- A map is `n`-connected if and only if it has the disk lifting property in all dimensions
`q ≤ n` (tom Dieck, *Transformation Groups*, p. 104–105). -/
theorem isNConnected_iff_hasDiskLifting {n : ℕ} :
    f.IsNConnected n ↔ ∀ q ≤ n, HasDiskLifting f q :=
  ⟨fun h _ hq ↦ h.hasDiskLifting hq, isNConnected_of_hasDiskLifting⟩

/-- If `g ∘ f` is `n`-connected and `g` is `(n + 1)`-connected, then `f` is `n`-connected. -/
theorem isNConnected_of_comp {W : Type*} [TopologicalSpace W] {g : C(Z, W)} {n : ℕ}
    (hgf : (g.comp f).IsNConnected n) (hg : g.IsNConnected (n + 1)) : f.IsNConnected n :=
  isNConnected_of_hasDiskLifting fun _ hq ↦
    (hgf.hasDiskLifting hq).of_comp (hg.hasDiskLifting (by omega))

end Lifting

end TopComb
