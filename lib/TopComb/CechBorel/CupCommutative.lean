module

public import TopComb.CechBorel.Cup

@[expose] public section

/-!
# Graded commutativity of the product of Čech–Borel cohomology

`x ∪ y = (−1)^{pq} y ∪ x` for `x ∈ Ȟᵖ_G(A, B₁; ρ₁)`, `y ∈ Ȟ^q_G(A, B₂; ρ₂)` and pairings with
`μ'(b, a) = μ(a, b)` (`CechBorel.cup_comm`).

**Proof.** The operator that reverses the order of tuples, with the sign `(−1)^{n(n+1)/2}` in
degree `n`, commutes with the boundary and has the same carriers as the identity, so it induces the
identity in cohomology. It interchanges the front and the back of tuples.
-/

noncomputable section

open CategoryTheory Finset Finsupp TopComb.Smith TopComb.Cech
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Reversal

variable {R : Type v} [CommRing R] {W : Type u}

variable (R) in
/-- **The sign of the reversal** of `n + 1` entries, `(−1)^{n(n+1)/2}`. -/
def revSign : ℕ → R
  | 0 => 1
  | n + 1 => (-1) ^ (n + 1) * revSign n

theorem revSign_mul_self (n : ℕ) : revSign R n * revSign R n = 1 := by
  induction n with
  | zero => exact one_mul 1
  | succ n ih =>
    rw [revSign, mul_mul_mul_comm, ih, mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem revSign_add (p q : ℕ) :
    revSign R (p + q) = (-1) ^ (p * q) * (revSign R p * revSign R q) := by
  induction q with
  | zero => rw [add_zero, mul_zero, pow_zero, revSign, mul_one, one_mul]
  | succ q ih =>
    rw [← add_assoc, revSign, ih, revSign]
    ring

variable (R W) in
/-- **The reversal** `[v₀, …, vₙ] ↦ (−1)^{n(n+1)/2} [vₙ, …, v₀]` of tuple chains. -/
def revLinear (n : ℕ) : TupleChain W R n →ₗ[R] TupleChain W R n :=
  revSign R n • lmapDomain R R fun v => v ∘ Fin.rev

theorem revLinear_single {n : ℕ} (v : Fin (n + 1) → W) :
    revLinear R W n (single v 1) = revSign R n • single (v ∘ Fin.rev) 1 := by
  rw [revLinear, LinearMap.smul_apply, lmapDomain_apply, mapDomain_single]

theorem revLinear_mem {n : ℕ} {s : Finset W} {z : TupleChain W R n} (hz : z ∈ chainsOn R n s) :
    revLinear R W n z ∈ chainsOn R n s := by
  refine map_mem_chainsOn _ (fun v hv => ?_) hz
  rw [revLinear_single]
  exact Submodule.smul_mem _ _ (single_mem_chainsOn (fun i => hv _) 1)

/-- **The reversal commutes with the boundary.** -/
theorem tupleBoundary_revLinear (n : ℕ) (z : TupleChain W R (n + 1)) :
    tupleBoundary R n (revLinear R W (n + 1) z) = revLinear R W n (tupleBoundary R n z) := by
  refine LinearMap.congr_fun (f := tupleBoundary R n ∘ₗ revLinear R W (n + 1))
    (g := revLinear R W n ∘ₗ tupleBoundary R n) (lhom_ext' fun v => LinearMap.ext_ring ?_) z
  change tupleBoundary R n (revLinear R W (n + 1) (single v 1)) =
    revLinear R W n (tupleBoundary R n (single v 1))
  rw [revLinear_single, map_smul, tupleBoundary_single, tupleBoundary_single, map_sum,
    Finset.smul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  have e : (v ∘ Fin.rev) ∘ j.succAbove = (v ∘ (Fin.rev j).succAbove) ∘ Fin.rev :=
    funext fun i => congrArg v (Fin.rev_succAbove j i)
  rw [Fin.revPerm_apply, e, map_smul, revLinear_single, smul_smul, smul_smul, Fin.val_rev, revSign]
  congr 1
  have hj : (j : ℕ) + (n + 1 - j) = n + 1 := by omega
  have : ((-1 : R) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1) ^ (n + 1) * revSign R n * (-1) ^ (j : ℕ)
      = (-1) ^ ((j : ℕ) + (n + 1 - j)) * revSign R n * (-1) ^ (j : ℕ) := by rw [hj]
    _ = ((-1 : R) ^ (j : ℕ) * (-1) ^ (j : ℕ)) * ((-1) ^ (n + 1 - (j : ℕ)) * revSign R n) := by
      rw [pow_add]; ring
    _ = _ := by rw [this, one_mul]; congr 2; omega

end Reversal

section Cocycles

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ : Representation R G M} {ρ₁ : Representation R G M₁}
  {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
  {K L L₁ L₂ L₃ : PreAbstractSimplicialComplex W}

variable (R K L) in
/-- **The reversal as an operator.** -/
def revOperator (n : ℕ) : TupleOperator (MonoidHom.id G) K L K L R n n where
  toLinearMap := revLinear R W n
  map_smul' g z := by
    refine LinearMap.congr_fun (f := revLinear R W n ∘ₗ chainMap R (g • ·) n)
      (g := chainMap R (g • ·) n ∘ₗ revLinear R W n)
      (lhom_ext' fun v => LinearMap.ext_ring ?_) z
    change revLinear R W n (chainMap R (g • ·) n (single v 1)) =
      chainMap R (g • ·) n (revLinear R W n (single v 1))
    rw [chainMap_single, revLinear_single, revLinear_single, map_smul, chainMap_single]
    rfl
  carries s hs := ⟨s, hs, fun _ hz => revLinear_mem hz⟩
  carries_rel s hs := ⟨s, hs, fun _ hz => revLinear_mem hz⟩

/-- The tuple with the reversed order. -/
def Tuple.rev {n : ℕ} (w : Tuple K n) : Tuple K n :=
  w.comp Fin.rev

/-- **The reversed cochain** `w ↦ (−1)^{n(n+1)/2} c(wₙ, …, w₀)`. -/
def revCochain {n : ℕ} (c : cochains K L ρ n) : cochains K L ρ n :=
  (revOperator R K L n).pull LinearMap.id (fun _ _ => rfl) c

theorem revCochain_apply {n : ℕ} (c : cochains K L ρ n) (w : Tuple K n) :
    (revCochain c).1 w = revSign R n • c.1 w.rev := by
  refine (TupleOperator.pull_apply _ _ _ c w).trans ?_
  change evalChain c (revLinear R W n (single w.1 1)) = _
  rw [revLinear_single, map_smul, evalChain_single, value_of_spans c (w.2.comp _)]
  rfl

theorem coboundary_revCochain {n : ℕ} (c : cochains K L ρ n) :
    coboundary K L ρ n (revCochain c) = revCochain (coboundary K L ρ n c) := by
  refine Subtype.ext (funext fun w => ?_)
  have hpull : ∀ {m : ℕ} (e : cochains K L ρ m) (v : Tuple K m), (revCochain e).1 v =
      evalChain e (revLinear R W m (single v.1 1)) := fun _ _ => rfl
  obtain ⟨s, hs, hw⟩ := w.2
  have h : single w.1 (1 : R) ∈ chainsOn R (n + 1) s := single_mem_chainsOn hw 1
  have h₁ := evalChain_tupleBoundary (revCochain c) hs h
  rw [evalChain_single, value_of_spans _ w.2] at h₁
  refine h₁.symm.trans ?_
  have h₂ : ∀ z ∈ chainsOn R n s, evalChain (revCochain c) z = evalChain c (revLinear R W n z) :=
    fun z hz => eq_on_chainsOn (evalChain (revCochain c)) (evalChain c ∘ₗ revLinear R W n)
      (fun v hv => by
        rw [evalChain_single, value_of_spans _ ⟨s, hs, hv⟩]
        exact hpull c _) hz
  rw [h₂ _ (tupleBoundary_mem_chainsOn h), ← tupleBoundary_revLinear,
    evalChain_tupleBoundary c hs (revLinear_mem h)]
  exact (hpull _ w).symm

/-- The reversed cocycle. -/
def revCocycle {n : ℕ} (c : cocycles K L ρ n) : cocycles K L ρ n :=
  ⟨revCochain c.1, by
    rw [mem_cocycles, coboundary_revCochain, mem_cocycles.1 c.2]
    exact map_zero _⟩

/-- **The reversal induces the identity in cohomology.** -/
theorem cocycleClass_revCocycle {n : ℕ} (c : cocycles K L ρ n) :
    cocycleClass K L ρ n (revCocycle c) = cocycleClass K L ρ n c := by
  have hid : ∀ (g : G) (w : W), id (g • w) = MonoidHom.id G g • id w := fun _ _ => rfl
  refine cocycleClass_pull_eq (revOperator R K L)
    (TupleOperator.ofMap id hid (Carries.id_of_le le_rfl) (Carries.id_of_le le_rfl) R) id hid
    tupleBoundary_revLinear (fun _ z => tupleBoundary_chainMap R id z) (fun z => ?_)
    (fun s hs => ⟨s, hs, fun _ hw => hw, fun n z hz =>
      ⟨revLinear_mem hz, chainMap_mem_chainsOn (fun _ hw => hw) hz⟩⟩)
    (fun s hs => ⟨s, hs, fun _ hw => hw, fun n z hz =>
      ⟨revLinear_mem hz, chainMap_mem_chainsOn (fun _ hw => hw) hz⟩⟩)
    LinearMap.id (fun _ _ => rfl) c (revCocycle c) c rfl
    (TupleOperator.pull_ofMap (ρ₁ := ρ) id hid _ _ LinearMap.id (fun _ _ => rfl) n c.1).symm
  refine LinearMap.congr_fun (f := augmentation R W ∘ₗ revLinear R W 0)
    (g := augmentation R W ∘ₗ chainMap R id 0) (lhom_ext' fun v => LinearMap.ext_ring ?_) z
  change augmentation R W (revLinear R W 0 (single v 1)) =
    augmentation R W (chainMap R id 0 (single v 1))
  rw [revLinear_single, map_smul, chainMap_single, augmentation_single, augmentation_single,
    revSign, one_smul]

/-- **Graded commutativity of the product** in equivariant tuple cohomology. -/
theorem tupleCohomologyCup_comm (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (μ' : CoeffPairing ρ₂ ρ₁ ρ₃)
    (hμ : ∀ a b, μ'.toLinearMap b a = μ.toLinearMap a b) (hL : CupSpans L₁ L₂ L₃)
    (hL' : CupSpans L₂ L₁ L₃) {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (x : tupleCohomology K L₁ ρ₁ p) (y : tupleCohomology K L₂ ρ₂ q) :
    tupleCohomologyCup μ hL h x y = (-1 : R) ^ (p * q) • tupleCohomologyCup μ' hL' h' y x := by
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  obtain ⟨d, rfl⟩ := exists_cocycleClass y
  have e : tupleCohomologyCup μ' hL' h' (cocycleClass K L₂ ρ₂ q d) (cocycleClass K L₁ ρ₁ p c) =
      cocycleClass K L₃ ρ₃ n (cupCocycle μ' hL' h' (revCocycle d) (revCocycle c)) := by
    rw [← tupleCohomologyCup_cocycleClass, cocycleClass_revCocycle, cocycleClass_revCocycle]
  rw [e, tupleCohomologyCup_cocycleClass, ← map_smul]
  refine (cocycleClass_revCocycle _).symm.trans (congrArg _ (Subtype.ext (Subtype.ext
    (funext fun w => ?_))))
  have e₁ : w.rev.comp (frontPos h) = (w.comp (backPos h')).rev :=
    Subtype.ext (funext fun i => congrArg w.1 (Fin.ext (by
      simp only [Fin.val_rev, frontPos, backPos]
      omega)))
  have e₂ : w.rev.comp (backPos h) = (w.comp (frontPos h')).rev :=
    Subtype.ext (funext fun i => congrArg w.1 (Fin.ext (by
      simp only [Fin.val_rev, frontPos, backPos]
      omega)))
  have h₁ : (revCochain (cupCochain μ hL h c.1 d.1)).1 w = revSign R n •
      μ.toLinearMap (c.1.1 (w.comp (backPos h')).rev) (d.1.1 (w.comp (frontPos h')).rev) := by
    rw [revCochain_apply, cupCochain_apply, e₁, e₂]
  have h₂ : (cupCochain μ' hL' h' (revCochain d.1) (revCochain c.1)).1 w =
      (revSign R p * revSign R q) •
        μ.toLinearMap (c.1.1 (w.comp (backPos h')).rev) (d.1.1 (w.comp (frontPos h')).rev) := by
    rw [cupCochain_apply, revCochain_apply, revCochain_apply, map_smul, LinearMap.map_smul₂, hμ,
      smul_smul]
  refine h₁.trans (Eq.trans ?_ (congrArg ((-1 : R) ^ (p * q) • ·) h₂).symm)
  subst h
  rw [revSign_add, smul_smul]

end Cocycles

section Colimit

variable {G : Type} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G M₁}
  {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃} {A B₁ B₂ B₃ : Set X}

/-- **Graded commutativity**: `x ∪ y = (−1)^{pq} y ∪ x`. -/
theorem cup_comm (μ : CoeffPairing ρ₁ ρ₂ ρ₃) (μ' : CoeffPairing ρ₂ ρ₁ ρ₃)
    (hμ : ∀ a b, μ'.toLinearMap b a = μ.toLinearMap a b) (hB : B₃ ⊆ B₁ ∪ B₂)
    (hB' : B₃ ⊆ B₂ ∪ B₁) {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (x : cohomologyIn A B₁ ρ₁ p) (y : cohomologyIn A B₂ ρ₂ q) :
    cup μ A hB h x y = (-1 : R) ^ (p * q) • cup μ' A hB' h' y x := by
  obtain ⟨𝒰, x, y, rfl, rfl⟩ := exists_toCohomologyIn_eq₂ x y
  rw [cup_toCohomologyIn, cup_toCohomologyIn, ← map_smul]
  exact congrArg _ (tupleCohomologyCup_comm μ μ' hμ _ _ h h' x y)

end Colimit

end TopComb.CechBorel
