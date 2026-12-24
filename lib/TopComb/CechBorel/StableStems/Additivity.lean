module

public import TopComb.CechBorel.FixedPointExercises.TwoCellExamples
public import TopComb.CechBorel.PullbackIdentities
public import TopComb.CechBorel.StableStems.SphereLoops

/-!
# Additivity of the squares on the mapping cones

* `TopComb.Cech.wedge_decomposition`: a class `w` of positive degree on a one-point union `A ∨ B` is
  the sum of the pullbacks of its restrictions to `A` and to `B`.
* `TopComb.Cech.coneSquare_mul`: the function `π_N(Sⁿ) → ℤ₂`, `1 < n < N`, that records whether
  `Sqᵏ` is nonzero on the mapping cone is a homomorphism.
* `TopComb.Cech.stemSquare`: the homomorphism `H_k : πˢ_{k-1} → ℤ₂` on the stable stem, `k ≥ 2`,
  with `TopComb.Cech.stemSquare_ι_mk_eq_one_iff`: `H_k[p] = 1` if and only if
  `Sqᵏ ≠ 0` on the mapping cone of `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TopComb.Smith Metric
open TauCeti
open scoped unitInterval Topology.Homotopy

namespace TopComb.Cech

open CechBorel

local notation "north" => TauCeti.sphereNorthPole

section Wedge

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [CompactSpace B]
  [T2Space A] [T2Space B] (a₀ : A) (b₀ : B)

instance : CompactSpace (PointedWedge a₀ b₀) :=
  isCompact_iff_compactSpace.1 ((isClosed_singleton.preimage continuous_snd).union
    (isClosed_singleton.preimage continuous_fst) :
      IsClosed {p : A × B | p.2 = b₀ ∨ p.1 = a₀}).isCompact

/-- The inclusion `A → A ∨ B`. -/
def wedgeInl : C(A, PointedWedge a₀ b₀) := ⟨fun a => ⟨(a, b₀), Or.inl rfl⟩, by fun_prop⟩

/-- The inclusion `B → A ∨ B`. -/
def wedgeInr : C(B, PointedWedge a₀ b₀) := ⟨fun b => ⟨(a₀, b), Or.inr rfl⟩, by fun_prop⟩

/-- The retraction `A ∨ B → A`. -/
def wedgeFst : C(PointedWedge a₀ b₀, A) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The retraction `A ∨ B → B`. -/
def wedgeSnd : C(PointedWedge a₀ b₀, B) := ⟨fun p => p.1.2, by fun_prop⟩

theorem eq_groupMap_wedgeSnd {n : ℕ} (z : CohomologyGroup (ZMod 2) (PointedWedge a₀ b₀) n)
    (hz : groupMap (wedgeInl a₀ b₀).continuous n z = 0) :
    z = groupMap (wedgeSnd a₀ b₀).continuous n (groupMap (wedgeInr a₀ b₀).continuous n z) := by
  let M := fieldCoeff.{0, 0} (ZMod 2)
  let S : Set (PointedWedge a₀ b₀) := {p | p.1.2 = b₀}
  have hS : IsClosed S := isClosed_singleton.preimage (wedgeSnd a₀ b₀).continuous
  have h1 := bijective_cohomologyMap_of_isClosedMap M n (wedgeSnd a₀ b₀).continuous
    (wedgeSnd a₀ b₀).continuous.isClosedMap (fun b => ⟨wedgeInr a₀ b₀ b, rfl⟩) (A := S)
      (B := {b₀}) rfl (fun p hp q hq hpq =>
        Subtype.ext (Prod.ext ((p.2.resolve_left hp).trans (q.2.resolve_left hq).symm) hpq))
  have h2 : ∃ y, z = groupMap (wedgeSnd a₀ b₀).continuous n y := by
    let r : S → A := fun p => p.1.1.1
    have hr : Continuous r := by fun_prop
    have e1 : groupMap (R := ZMod 2) (continuous_subtype_val (p := (· ∈ S))) n z = 0 := by
      refine .trans ?_ ((congrArg (groupMap hr n) hz).trans (map_zero _))
      rw [← groupMap_comp hr (wedgeInl a₀ b₀).continuous ((wedgeInl a₀ b₀).continuous.comp hr)]
      congr 2
      exact funext fun p => Subtype.ext (Prod.ext rfl p.2)
    obtain ⟨y, rfl⟩ := (exact_closedPair₁ S M n hS z).1 e1
    obtain ⟨y', rfl⟩ := h1.2 y
    refine ⟨relPull (ZMod 2) continuous_id (empty_subset _) n y', ?_⟩
    refine (LinearMap.congr_fun (KTheory.relForget_eq (R := ZMod 2) (A := S) n) _).symm.trans ?_
    refine (relPull_relPull (R := ZMod 2) continuous_id (wedgeSnd a₀ b₀).continuous
      (wedgeSnd a₀ b₀).continuous (fun _ => rfl) (empty_subset _) subset_rfl (empty_subset _)
        y').trans ?_
    exact (relPull_relPull (wedgeSnd a₀ b₀).continuous continuous_id
      (wedgeSnd a₀ b₀).continuous (fun _ => rfl) (empty_subset _) (empty_subset _)
        (empty_subset _) y').symm
  obtain ⟨y, rfl⟩ := h2
  rw [← groupMap_comp (wedgeInr a₀ b₀).continuous (wedgeSnd a₀ b₀).continuous continuous_id]
  exact congrArg _ (relPull_eq_self continuous_id (fun _ => rfl) (empty_subset _) y).symm

/-- **The cohomology of a one-point union**: a class `w ∈ Ȟⁿ(A ∨ B; ℤ₂)`, `n ≥ 1`, is the sum of
the pullbacks of its restrictions to `A` and to `B` under the retractions. -/
theorem wedge_decomposition {n : ℕ} (hn : n ≠ 0)
    (w : CohomologyGroup (ZMod 2) (PointedWedge a₀ b₀) n) :
    w = groupMap (wedgeFst a₀ b₀).continuous n (groupMap (wedgeInl a₀ b₀).continuous n w) +
      groupMap (wedgeSnd a₀ b₀).continuous n (groupMap (wedgeInr a₀ b₀).continuous n w) := by
  have h := eq_groupMap_wedgeSnd a₀ b₀ (w - groupMap (wedgeFst a₀ b₀).continuous n
    (groupMap (wedgeInl a₀ b₀).continuous n w)) (by
      rw [map_sub, groupMap_groupMap (wedgeInl a₀ b₀).continuous (wedgeFst a₀ b₀).continuous
        continuous_id fun _ => rfl, sub_eq_zero]
      exact (relPull_eq_self continuous_id (fun _ => rfl) (empty_subset _) _).symm)
  rw [map_sub, groupMap_groupMap (wedgeInr a₀ b₀).continuous (wedgeFst a₀ b₀).continuous
    (continuous_const (y := a₀)) fun _ => rfl, groupMap_const a₀ hn, sub_zero] at h
  exact sub_eq_iff_eq_add'.1 h

variable {T : Type} [TopologicalSpace T] (P : C(A, T)) (Q : C(B, T)) (h : P a₀ = Q b₀)

open scoped Classical in
/-- The map `A ∨ B → T` given by `P` on `A` and by `Q` on `B`. -/
def wedgeLift : C(PointedWedge a₀ b₀, T) where
  toFun p := if p.1.2 = b₀ then P p.1.1 else Q p.1.2
  continuous_toFun := by
    have h1 : IsClosed {p : PointedWedge a₀ b₀ | p.1.2 = b₀} :=
      isClosed_singleton.preimage (wedgeSnd a₀ b₀).continuous
    have h2 : IsClosed {p : PointedWedge a₀ b₀ | p.1.1 = a₀} :=
      isClosed_singleton.preimage (wedgeFst a₀ b₀).continuous
    rw [← continuousOn_univ, show (univ : Set (PointedWedge a₀ b₀)) =
      {p | p.1.2 = b₀} ∪ {p | p.1.1 = a₀} from (eq_univ_of_forall fun p => p.2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h1 h2
    · exact (P.continuous.comp (wedgeFst a₀ b₀).continuous).continuousOn.congr
        fun p hp => ite_eq_left hp
    · refine (Q.continuous.comp (wedgeSnd a₀ b₀).continuous).continuousOn.congr fun p hp => ?_
      change (if p.1.2 = b₀ then P p.1.1 else Q p.1.2) = Q p.1.2
      split_ifs with h3
      · rw [show p.1.1 = a₀ from hp, h3, h]
      · rfl

omit [CompactSpace A] [CompactSpace B] in
theorem wedgeLift_inl (a : A) : wedgeLift a₀ b₀ P Q h (wedgeInl a₀ b₀ a) = P a := ite_eq_left rfl

omit [CompactSpace A] [CompactSpace B] in
theorem wedgeLift_inr (b : B) : wedgeLift a₀ b₀ P Q h (wedgeInr a₀ b₀ b) = Q b := by
  classical
  change (if b = b₀ then P a₀ else Q b) = Q b
  split_ifs with h3
  · rw [h3, h]
  · rfl

end Wedge

section Additivity

variable {k n N : ℕ}

theorem groupMap_eq_self_of_homotopic {S : Type} [TopologicalSpace S] [T2Space S]
    [ParacompactSpace S] {c : C(S, S)} (hc : c.Homotopic (ContinuousMap.id S)) {n : ℕ}
    (w : CohomologyGroup (ZMod 2) S n) : groupMap c.continuous n w = w := by
  obtain ⟨F⟩ := hc
  exact (KTheory.relPull_eq_of_homotopy c.continuous continuous_id F F.continuous
    F.map_zero_left F.map_one_left (A := ∅) (B := ∅) (fun _ _ h => h.elim) (empty_subset _)
      (empty_subset _) w).trans (relPull_eq_self continuous_id (fun _ => rfl) (empty_subset _) w)

/-- **Additivity of functional squares**: let `P, Q, R : Sᴺ → Sⁿ`, `n < N`, and let
`c₁, c₂ : Sᴺ → Sᴺ` be maps homotopic to the identity such that at every point `s` either `c₂(s)` is
the base point and `R(s) = P(c₁(s))`, or `c₁(s)` is the base point and `R(s) = Q(c₂(s))`. Then `P`,
`Q` and `R` have functional squares `w₁`, `w₂` and `w₁ + w₂`. -/
theorem exists_isFunctionalSquare_add (hn : 2 ≤ n) (hN : n < N) (h : k + n = N + 1)
    (u : CohomologyGroup (ZMod 2) (UnitSphere (n + 1)) n) (s₀ : UnitSphere (N + 1))
    {P Q R : C(UnitSphere (N + 1), UnitSphere (n + 1))} (h0 : P s₀ = Q s₀)
    {c₁ c₂ : C(UnitSphere (N + 1), UnitSphere (N + 1))} (h1 : c₁.Homotopic (.id _))
    (h2 : c₂.Homotopic (.id _))
    (hR : ∀ s, c₂ s = s₀ ∧ R s = P (c₁ s) ∨ c₁ s = s₀ ∧ R s = Q (c₂ s)) :
    ∃ w₁ w₂, IsFunctionalSquare P h u w₁ ∧ IsFunctionalSquare Q h u w₂ ∧
      IsFunctionalSquare R h u (w₁ + w₂) := by
  have hz := subsingleton_unitSphere (N := N) (i := n) (by omega) (by omega)
  have hW : Subsingleton (CohomologyGroup (ZMod 2) (PointedWedge s₀ s₀) n) := ⟨fun x y => by
    rw [wedge_decomposition s₀ s₀ (by omega) x, wedge_decomposition s₀ s₀ (by omega) y]
    congr 2 <;> exact Subsingleton.elim _ _⟩
  obtain ⟨w, hw⟩ := exists_isFunctionalSquare_sphere hN h hW (wedgeLift s₀ s₀ P Q h0) u
  let c : C(UnitSphere (N + 1), PointedWedge s₀ s₀) :=
    ⟨fun s => ⟨(c₁ s, c₂ s), (hR s).imp And.left And.left⟩, by fun_prop⟩
  refine ⟨_, _, hw.comp (wedgeInl s₀ s₀) (wedgeLift_inl s₀ s₀ P Q h0),
    hw.comp (wedgeInr s₀ s₀) (wedgeLift_inr s₀ s₀ P Q h0), ?_⟩
  have h3 := hw.comp (f := R) c fun s => by
    rcases hR s with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h4, ← wedgeLift_inl s₀ s₀ P Q h0]
      exact congrArg _ (Subtype.ext (Prod.ext rfl h3))
    · rw [h4, ← wedgeLift_inr s₀ s₀ P Q h0]
      exact congrArg _ (Subtype.ext (Prod.ext h3 rfl))
  have h4 : groupMap c.continuous N w = groupMap (wedgeInl s₀ s₀).continuous N w +
      groupMap (wedgeInr s₀ s₀).continuous N w := by
    conv_lhs => rw [wedge_decomposition s₀ s₀ (by omega) w]
    rw [map_add,
      groupMap_groupMap c.continuous (wedgeFst s₀ s₀).continuous c₁.continuous fun _ => rfl,
      groupMap_groupMap c.continuous (wedgeSnd s₀ s₀).continuous c₂.continuous fun _ => rfl,
      groupMap_eq_self_of_homotopic h1, groupMap_eq_self_of_homotopic h2]
  rwa [h4] at h3

/-- The class of a generalized loop in the homotopy group. -/
def loopClass {X : Type} [TopologicalSpace X] {x : X} (p : Ω^ (Fin N) X x) : π_ N X x := ⟦p⟧

/-- The product of the classes of two generalized loops. -/
theorem loopClass_mul [NeZero N] {X : Type} [TopologicalSpace X] {x : X} (i : Fin N)
    (p q : Ω^ (Fin N) X x) : loopClass p * loopClass q = loopClass (GenLoop.transAt i q p) :=
  HomotopyGroup.mul_spec

theorem toSphere_sphereGenLoop [NeZero N] :
    GenLoop.toSphere (sphereGenLoop N) = ContinuousMap.id _ := by
  ext s
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective N s
  rw [GenLoop.toSphere_cubeToSphere, sphereGenLoop_apply]
  rfl

/-- **The squares on the mapping cones define a homomorphism** `π_N(Sⁿ) → ℤ₂`, `1 < n < N`. -/
theorem coneSquare_mul [NeZero N] (hn : 2 ≤ n) (hN : n < N) (h : k + n = N + 1)
    (a b : π_ N (UnitSphere (n + 1)) (north n)) :
    coneSquare hn hN h (a * b) = coneSquare hn hN h a + coneSquare hn hN h b := by
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  have i : Fin N := 0
  let c := sphereGenLoop N
  have hc : ∀ r : Ω^ (Fin N) (UnitSphere (N + 1)) (north N),
      loopClass r = loopClass c → (GenLoop.toSphere r).Homotopic (.id _) := fun r hr => by
    rw [← toSphere_sphereGenLoop]
    exact (GenLoop.homotopic_iff_toSphere.1 (Quotient.exact hr)).homotopic
  have h1 : loopClass (GenLoop.transAt i GenLoop.const c) = loopClass c :=
    (loopClass_mul i c GenLoop.const).symm.trans (mul_one _)
  have h2 : loopClass (GenLoop.transAt i c GenLoop.const) = loopClass c :=
    (loopClass_mul i GenLoop.const c).symm.trans (one_mul _)
  obtain ⟨u, hu, -⟩ := exists_sphereGenerator (N := n) (by omega)
  obtain ⟨w₁, w₂, hP, hQ, hR⟩ := exists_isFunctionalSquare_add (k := k) hn hN h u (north N)
    (P := GenLoop.toSphere p) (Q := GenLoop.toSphere q)
    (R := GenLoop.toSphere (GenLoop.transAt i q p))
    (by rw [GenLoop.toSphere_sphereNorthPole, GenLoop.toSphere_sphereNorthPole])
    (hc _ h1) (hc _ h2) fun s => by
      obtain ⟨z, rfl⟩ := cubeToSphere_surjective N s
      rw [GenLoop.toSphere_cubeToSphere, GenLoop.toSphere_cubeToSphere,
        GenLoop.toSphere_cubeToSphere, GenLoop.transAt, GenLoop.transAt, GenLoop.transAt,
        GenLoop.coe_copy, GenLoop.coe_copy, GenLoop.coe_copy]
      by_cases hz : (z i : ℝ) ≤ 1 / 2
      · refine Or.inr ?_
        rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz, sphereGenLoop_apply,
          GenLoop.toSphere_cubeToSphere]
        exact ⟨rfl, rfl⟩
      · refine Or.inl ?_
        rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz, sphereGenLoop_apply,
          GenLoop.toSphere_cubeToSphere]
        exact ⟨rfl, rfl⟩
  refine (congrArg (coneSquare hn hN h) (loopClass_mul i p q)).trans ?_
  have k1 := (coneSquare_mk_eq_one_iff hn hN h p).trans (hP.ne_zero_iff hn hN h hu)
  have k2 := (coneSquare_mk_eq_one_iff hn hN h q).trans (hQ.ne_zero_iff hn hN h hu)
  have k3 := (coneSquare_mk_eq_one_iff hn hN h _).trans (hR.ne_zero_iff hn hN h hu)
  obtain ⟨g, hg, hg'⟩ := exists_sphereGenerator (N := N) (by omega)
  have key : ∀ x y z : ZMod 2, (z = 1 ↔ ¬(x = 1 ↔ y = 1)) → z = x + y := by decide
  refine key _ _ _ (k3.trans (.trans ?_ (not_congr (iff_congr k1 k2)).symm))
  have hgg : g + g = 0 := by
    rw [← two_smul (ZMod 2) g, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rcases hg' w₁ with rfl | rfl <;> rcases hg' w₂ with rfl | rfl <;> simp [hg, hgg]

end Additivity

section Stem

variable {k : ℕ}

/-- The homomorphism `π_{K+j+2}(Sʲ⁺²) → ℤ₂` recording `Sq^{K+1}` on the mapping cones, `K ≥ 1`. -/
def stemSquareAt (K : ℕ) (hK : 1 ≤ K) (j : ℕ) :
    (stableStemSequence K).obj j ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun a : Additive (π_ (K + j + 2) (UnitSphere (j + 2 + 1)) (north (j + 2))) =>
      coneSquare (k := K + 1) (Nat.le_add_left 2 j) (by omega) (by omega) a.toMul)
    fun a b => coneSquare_mul _ _ _ a.toMul b.toMul)

/-- **The homomorphism `H_{K+1} : πˢ_K → ℤ₂`** on the stable stem, `K ≥ 1`: its value on the class
of a map `p : Sᴷ⁺ᵐ → Sᵐ`, `m ≥ 2`, is `1` if and only if `Sq^{K+1}` is nonzero on `Ȟᵐ` of the
mapping cone of `p` (`TopComb.Cech.stemSquare_ι_mk_eq_one_iff`). -/
def stemSquare (K : ℕ) (hK : 1 ≤ K) : stableStem K →+ ZMod 2 :=
  (stableStem.desc K (stemSquareAt K hK) fun j => by
    rw [stableStemSequence_map_succ]
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => ?_)
    exact coneSquare_sphereSuspensionHom (k := K + 1) (Nat.le_add_left 2 j) (by omega) (by omega)
      (by omega) (by omega) (by omega) a.toMul).hom

theorem stemSquare_ι {K : ℕ} (hK : 1 ≤ K) (j : ℕ)
    (a : π_ (K + j + 2) (UnitSphere (j + 2 + 1)) (north (j + 2))) :
    stemSquare K hK (stableStem.ι K j (Additive.ofMul a)) =
      coneSquare (k := K + 1) (Nat.le_add_left 2 j) (by omega) (by omega) a :=
  stableStem.ι_desc_apply K _ _ j (Additive.ofMul a)

/-- **The value of `H_{K+1}`** on the class of a generalized loop. -/
theorem stemSquare_ι_mk_eq_one_iff {K : ℕ} (hK : 1 ≤ K) (j : ℕ)
    (p : Ω^ (Fin (K + j + 2)) (UnitSphere (j + 2 + 1)) (north (j + 2)))
    (h : K + 1 + (j + 2) = K + j + 2 + 1) :
    stemSquare K hK (stableStem.ι K j (Additive.ofMul (loopClass p))) = 1 ↔
      sq (∅ : Set (MapCone (GenLoop.toSphere p))) (K + 1) (j + 2) (K + j + 2 + 1) h ≠ 0 := by
  rw [stemSquare_ι]
  exact coneSquare_mk_eq_one_iff _ _ _ p

end Stem

end TopComb.Cech
