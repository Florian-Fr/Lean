module

public import TopComb.EquivariantGoreskyMacPherson.ComplementCohomology

/-!
# The summands of the cohomology of the complement of a `c`-arrangement

Let `A` be a `c`-arrangement, `c ≥ 2`, let `x < ⊤` with `codim (W x) = c r`, let `q = (c - 1) r`,
and let `M_x = A.upperOpen x` be the complement of the subspaces `W a` with `x ≤ a < ⊤`. Then
`H^q(M_x; R)` is isomorphic to the reduced homology `H̃_{r-2}(Δ(x, ⊤); R)` of the order complex of
the open interval, for every commutative ring `R`. If a linear automorphism `g` with
`g (W a) = W (γ a)` fixes `x`, then the pullback along `g` corresponds to the inverse of the action
of `γ` on the homology, multiplied by the sign of the determinant of `g` on `V ⧸ W x`.

* `TopComb.FlatSystem.pullLinear`: the pullback `Hⁿ(A.upperOpen y; R) → Hⁿ(A.upperOpen x; R)` along
  a linear automorphism with `γ x = y`.
* `TopComb.FlatSystem.IsCArrangement.exists_summandEquiv`: the description of the summand.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module TauCeti
open TopComb.PolyhedralProducts TopComb.MomentAngleRing TopComb.ConfigurationCohomology
open scoped Simplicial

namespace TopComb.FlatSystem

open EquivariantGM AlexanderDuality

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) (R : Type) [CommRing R]

section Pullback

variable {γ : L ≃o L} {g : V ≃L[ℝ] V} (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a))

/-- The pullback `g^* : Hⁿ(A.upperOpen y; R) → Hⁿ(A.upperOpen x; R)` along a linear automorphism `g`
with `g (W a) = W (γ a)`, for `γ x = y`. -/
def pullLinear (n : ℕ) {x y : L} (h : γ x = y) :
    CohomologyGroup R (TopCat.of (A.upperOpen y)) n →ₗ[R]
      CohomologyGroup R (TopCat.of (A.upperOpen x)) n :=
  degPull R (restrictLinear g (mem_upperOpen_iff hg h)) n

theorem evalUpper_pullLinear (n : ℕ) {x y : L} (h : γ x = y)
    (z : CohomologyGroup R (TopCat.of (A.upperOpen y)) n)
    (c : singularHomology (ModuleCat.of ℤ ℤ) n (TopCat.of (A.upperOpen x))) :
    A.evalUpper R n x (A.pullLinear R hg n h z) c =
      A.evalUpper R n y z (A.linearHomology (ModuleCat.of ℤ ℤ) n hg h c) :=
  evaluation_naturality R R (TopCat.ofHom (restrictLinear g (mem_upperOpen_iff hg h))) n z c

/-- The pullback along linear automorphisms is compatible with the inclusions. -/
theorem pullLinear_restrictCohomology (n : ℕ) {x y x' y' : L} (h : γ x = x') (h' : γ y = y')
    (hxy : x ≤ y) (hxy' : x' ≤ y') (z : CohomologyGroup R (TopCat.of (A.upperOpen y')) n) :
    A.pullLinear R hg n h (A.restrictCohomology R n hxy' z) =
      A.restrictCohomology R n hxy (A.pullLinear R hg n h' z) :=
  (degPull_comp R (openIncl (A.upperOpen_mono hxy'))
    (restrictLinear g (mem_upperOpen_iff hg h)) n z).symm.trans
      (degPull_comp R (restrictLinear g (mem_upperOpen_iff hg h'))
        (openIncl (A.upperOpen_mono hxy)) n z)

end Pullback

namespace IsCArrangement

variable {A} {c : ℕ} [IsCoatomistic L] (h : A.IsCArrangement c)

include h

omit [Fintype L] [IsCoatomistic L] in
/-- If `codim (W x) = c r`, then the chains of the open interval `(x, ⊤)` have at most `r - 1`
elements. -/
theorem nonDegenerate_eq_empty {x : L} {r n : ℕ} (hr : A.codim x = c * r) (hn : r ≤ n + 1) :
    (nerve (Ioo x ⊤)).nonDegenerate n = ∅ := by
  refine eq_empty_of_forall_notMem fun s hs => ?_
  have hs' : StrictMono s.obj := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).1 hs
  let t : Fin (n + 1) → L := fun i => (s.obj i).1
  have ht : ∀ i j, i < j → t i < t j := fun i j hij => hs' hij
  have key : ∀ i : ℕ, ∀ hi : i < n + 1, A.codim (t ⟨i, hi⟩) + c * (i + 1) ≤ A.codim x := by
    intro i
    induction i with
    | zero => exact fun hi => by simpa using h.codim_add_le (s.obj ⟨0, hi⟩).2.1
    | succ i ih =>
      intro hi
      have h₁ := ih (by lia)
      have h₂ := h.codim_add_le (ht ⟨i, by lia⟩ ⟨i + 1, hi⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
      calc _ = A.codim (t ⟨i + 1, hi⟩) + c + c * (i + 1) := by ring
        _ ≤ _ := (Nat.add_le_add_right h₂ _).trans h₁
  have h₁ := key n (Nat.lt_succ_self n)
  have h₂ := codim_pos (A := A) (s.obj ⟨n, Nat.lt_succ_self n⟩).2.2
  have h₃ : c * r ≤ c * (n + 1) := Nat.mul_le_mul_left c hn
  change 0 < A.codim (t ⟨n, Nat.lt_succ_self n⟩) at h₂
  lia

/-- **The summand of the cohomology at a flat**: let `c ≥ 2`, `q = (c - 1) r`, and let `x < ⊤` be an
element with `codim (W x) = c r`. For `d = r - 2` there is an isomorphism `E` of
`H̃_d(Δ(x, ⊤); R)` with the cohomology `H^q(A.upperOpen x; R)`. Let `g` be a linear automorphism and
`γ` an automorphism of the lattice with `g (W a) = W (γ a)` and `γ x = x`. Then
`g^* (E (γ_* u)) = ε • E u`, where `ε` is the sign of the determinant of `g` on `V ⧸ W x`. -/
theorem exists_summandEquiv (htop : A.space ⊤ = ⊤) (hc : 2 ≤ c) {q r : ℕ} (hq : q + r = c * r)
    {x : L} (hx : x < ⊤) (hr : A.codim x = c * r) {d : ℤ} (hd : d + 2 = r) :
    ∃ E : augCellHomology R R (nerve (Ioo x ⊤)) d ≃ₗ[R]
        CohomologyGroup R (TopCat.of (A.upperOpen x)) q,
      ∀ (γ : L ≃o L) (g : V ≃L[ℝ] V) (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a))
        (hγ : γ x = x) u,
        A.pullLinear R hg q hγ (E (reducedHomologyMap R R
          (nerveMap (intervalMap γ hγ).monotone.functor) d u)) =
          (SignType.sign (A.normalDet x g (A.le_comap_of_fixed hg hγ)) : ℤ) • E u := by
  have hr' : 1 ≤ r := by
    have h₁ := codim_pos (A := A) hx
    rw [hr] at h₁
    exact Nat.pos_of_mul_pos_left h₁
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr'
  obtain ⟨P, hP, hPn⟩ := exists_topPairing R R d n (by push_cast at hd; linarith)
  obtain ⟨e, he⟩ := A.exists_localPart_equiv q ℤ htop hx d (by
    rw [A.finrank_quotient, hr, ← hq, hd]
    push_cast
    ring)
  let H := singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of (A.upperOpen x))
  let ι : H ≃+ A.localPart (ModuleCat.of ℤ ℤ) q x :=
    { toFun := fun z => ⟨z, h.mem_localPart_of_codim htop hc ℤ hq hr z⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let ε := ι.trans e
  have hfin : (nerve (Ioo x ⊤)).Finite := finite_nerve_of_isAcyclicCat (Ioo x ⊤)
  have hP' := hP (nerve (Ioo x ⊤)) (h.nonDegenerate_eq_empty hr le_rfl)
  let ev := LinearEquiv.ofBijective _ (h.bijective_evaluation R htop q x)
  let E := LinearEquiv.ofBijective _ hP' ≪≫ₗ
    (LinearEquiv.ofBijective _ (bijective_precompAdd R R ε) ≪≫ₗ ev.symm)
  have hE : ∀ u z, A.evalUpper R q x (E u) z = P _ u (ε z) := fun u z =>
    DFunLike.congr_fun (ev.apply_symm_apply _) z
  refine ⟨E, fun γ g hg hγ u => ?_⟩
  refine (h.bijective_evaluation R htop q x).1 (AddMonoidHom.ext fun z => ?_)
  rw [A.evalUpper_pullLinear, hE, hPn, map_zsmul, AddMonoidHom.zsmul_apply, hE, ← map_zsmul]
  exact congrArg _ (he γ g hg hγ (ι z) (ι (A.linearHomology (ModuleCat.of ℤ ℤ) q hg hγ z)) rfl)

end IsCArrangement

end TopComb.FlatSystem
