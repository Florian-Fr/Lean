module

public import TopComb.WreathSquare.ElementaryAbelianDetection

@[expose] public section

/-!
# Detection by the regular elementary abelian subgroup

Let `E_0 = 1` and `E_{m+1} = E_m × ℤ/2`, embedded in the iterated wreath product
`𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2` by `(a, u) ↦ (a, a) u` (`WreathTower.elementaryHom`).

* `bijective_elementary_apply`: the group `E_m` acts simply transitively on the `2^m` letters, that
  is, it is the regular elementary abelian subgroup of the symmetric group;
* `eq_zero_of_groupRes_perm_two_pow`: **a class of `Hⁿ(Sym(2^{m+1}); 𝔽₂)` that restricts to zero on
  `E_{m+1}` and on `Sym(2^m) × Sym(2^m)` is zero.** This is Theorem 7.20 (1) of arXiv:2004.12350 for
  `p = 2`.

The proof is by induction on `m`. The wreath product `(G × G) ⋊ ℤ/2`, `G = Sym(2^m)`, has odd index
in `Sym(2^{m+1})`, so a class of `Sym(2^{m+1})` is detected on `G × G` and on `G × ℤ/2`. By
induction the classes of `G × ℤ/2` are detected on `E_m × ℤ/2 = E_{m+1}` and on
`Sym(2^{m-1}) × Sym(2^{m-1}) × ℤ/2`, and the last subgroup is conjugate in `Sym(2^{m+1})` to a
subgroup of `G × G`.

The reference is Definition 2.7 and Section 7.4.1 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück, G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350.
-/

noncomputable section

open Equiv TauCeti

namespace TopComb

open Height

namespace WreathSquare

variable {G K : Type} [Group G] [Group K]

/-- The homomorphism of wreath products `(K × K) ⋊ ℤ/2 → (G × G) ⋊ ℤ/2` induced by a homomorphism
`K → G`. -/
def wreathMap (φ : K →* G) : Wreath K →* Wreath G :=
  SemidirectProduct.map (φ.prodMap φ) (.id _) fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

end WreathSquare

namespace WreathTower

open WreathSquare GroupCohomologyTwo

/-! ### The regular elementary abelian subgroup -/

/-- The groups `E_m` together with their group structure. -/
def elementaryGrp : ℕ → GrpCat.{0}
  | 0 => GrpCat.of PUnit
  | m + 1 => GrpCat.of (elementaryGrp m × ℤˣ)

/-- **The elementary abelian group** `E_m`: `E_0` is trivial and `E_{m+1} = E_m × ℤ/2`. -/
def ElementaryGroup (m : ℕ) : Type := elementaryGrp m

instance (m : ℕ) : Group (ElementaryGroup m) := inferInstanceAs (Group (elementaryGrp m))

/-- The squares of the elements of `E_m` are trivial. -/
theorem elementaryGroup_mul_self {m : ℕ} (a : ElementaryGroup m) : a * a = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => exact Prod.ext (ih a.1) (Int.units_mul_self a.2)

instance (m : ℕ) : Finite (ElementaryGroup m) := by
  induction m with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ m ih => exact inferInstanceAs (Finite (ElementaryGroup m × ℤˣ))

/-- The group `E_m` has `2^m` elements. -/
theorem card_elementaryGroup (m : ℕ) : Nat.card (ElementaryGroup m) = 2 ^ m := by
  induction m with
  | zero => exact Nat.card_unique (α := PUnit)
  | succ m ih =>
    refine (Nat.card_prod (ElementaryGroup m) ℤˣ).trans ?_
    rw [ih, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, pow_succ]

/-- **The embedding `E_m → 𝒮_m`** of Definition 2.7 of arXiv:2004.12350: `E_{m+1} = E_m × ℤ/2` is
embedded in `(𝒮_m × 𝒮_m) ⋊ ℤ/2` by `(a, u) ↦ (a, a) u`. -/
def elementaryHom : ∀ m, ElementaryGroup m →* IteratedWreath m
  | 0 => .id PUnit
  | m + 1 => (wreathDiagonal (IteratedWreath m)).comp ((elementaryHom m).prodMap (.id ℤˣ))

theorem elementaryHom_injective : ∀ m, Function.Injective (elementaryHom m)
  | 0 => Function.injective_id
  | m + 1 => wreathDiagonal_injective.comp
      ((elementaryHom_injective m).prodMap Function.injective_id)

/-! ### Permutations of two blocks -/

/-- The homomorphism `Sym(2^m) × Sym(2^m) → Sym(2^{m+1})`, for the two blocks of letters. -/
def permPair (m : ℕ) :
    Perm (Fin (2 ^ m)) × Perm (Fin (2 ^ m)) →* Perm (Fin (2 ^ (m + 1))) :=
  (blocks m).permCongrHom.toMonoidHom.comp (Perm.sumCongrHom _ _)

@[simp] theorem permPair_inl {m : ℕ} (h : Perm (Fin (2 ^ m)) × Perm (Fin (2 ^ m)))
    (i : Fin (2 ^ m)) : permPair m h (blocks m (.inl i)) = blocks m (.inl (h.1 i)) := by
  change blocks m (sumCongr h.1 h.2 ((blocks m).symm (blocks m (.inl i)))) = _
  rw [symm_apply_apply]
  rfl

@[simp] theorem permPair_inr {m : ℕ} (h : Perm (Fin (2 ^ m)) × Perm (Fin (2 ^ m)))
    (i : Fin (2 ^ m)) : permPair m h (blocks m (.inr i)) = blocks m (.inr (h.2 i)) := by
  change blocks m (sumCongr h.1 h.2 ((blocks m).symm (blocks m (.inr i)))) = _
  rw [symm_apply_apply]
  rfl

/-- The homomorphism `(G × G) ⋊ ℤ/2 → Sym(2^{m+1})`, for `G = Sym(2^m)` and the two blocks. -/
def blockWreathHom (m : ℕ) : Wreath (Perm (Fin (2 ^ m))) →* Perm (Fin (2 ^ (m + 1))) :=
  (blocks m).permCongrHom.toMonoidHom.comp (sumPermHom (.id _))

theorem blockWreathHom_injective (m : ℕ) : Function.Injective (blockWreathHom m) :=
  (blocks m).permCongrHom.injective.comp (sumPermHom_injective _ Function.injective_id)

theorem blockWreathHom_comp_inl (m : ℕ) :
    (blockWreathHom m).comp SemidirectProduct.inl = permPair m :=
  MonoidHom.ext fun h ↦ congrArg (blocks m).permCongrHom (sumPermHom_inl (.id _) h)

theorem blockWreathHom_comp_wreathMap (m : ℕ) :
    (blockWreathHom m).comp (wreathMap (sylowHom m)) = sylowHom (m + 1) :=
  MonoidHom.ext fun _ ↦ rfl

/-- The wreath product `(G × G) ⋊ ℤ/2`, `G = Sym(2^m)`, has odd index in `Sym(2^{m+1})`. -/
theorem odd_index_range_blockWreathHom (m : ℕ) : Odd (blockWreathHom m).range.index := by
  refine (odd_index_range_sylowHom (m + 1)).of_dvd_nat (Subgroup.index_dvd_of_le ?_)
  rw [← blockWreathHom_comp_wreathMap]
  rintro _ ⟨g, rfl⟩
  exact ⟨_, rfl⟩

/-- The homomorphism `Sym(2^m) × ℤ/2 → Sym(2^{m+1})`: a permutation acts in the same way on both
blocks, and the generator of `ℤ/2` exchanges the blocks. -/
def permDiagonal (m : ℕ) : Perm (Fin (2 ^ m)) × ℤˣ →* Perm (Fin (2 ^ (m + 1))) :=
  (blockWreathHom m).comp (wreathDiagonal _)

section Diagonal

variable {m : ℕ} (g : Perm (Fin (2 ^ m))) (i : Fin (2 ^ m))

theorem permDiagonal_eq (u : ℤˣ) (y) : permDiagonal m (g, u) y =
    blocks m (sumCongr g g (blockSwapHom _ u ((blocks m).symm y))) := rfl

@[simp] theorem permDiagonal_one_inl :
    permDiagonal m (g, 1) (blocks m (.inl i)) = blocks m (.inl (g i)) := by
  rw [permDiagonal_eq, symm_apply_apply, map_one]
  rfl

@[simp] theorem permDiagonal_one_inr :
    permDiagonal m (g, 1) (blocks m (.inr i)) = blocks m (.inr (g i)) := by
  rw [permDiagonal_eq, symm_apply_apply, map_one]
  rfl

@[simp] theorem permDiagonal_neg_one_inl :
    permDiagonal m (g, -1) (blocks m (.inl i)) = blocks m (.inr (g i)) := by
  rw [permDiagonal_eq, symm_apply_apply, blockSwapHom_neg_one]
  rfl

@[simp] theorem permDiagonal_neg_one_inr :
    permDiagonal m (g, -1) (blocks m (.inr i)) = blocks m (.inl (g i)) := by
  rw [permDiagonal_eq, symm_apply_apply, blockSwapHom_neg_one]
  rfl

end Diagonal

/-- The embedding `ι_m : E_m → Sym(2^m)` of the regular elementary abelian subgroup. -/
def regularHom (m : ℕ) : ElementaryGroup m →* Perm (Fin (2 ^ m)) :=
  (sylowHom m).comp (elementaryHom m)

theorem regularHom_succ (m : ℕ) :
    regularHom (m + 1) = (permDiagonal m).comp ((regularHom m).prodMap (.id ℤˣ)) := by
  refine MonoidHom.ext fun a ↦ ?_
  rfl

theorem regularHom_injective (m : ℕ) : Function.Injective (regularHom m) :=
  (sylowHom_injective m).comp (elementaryHom_injective m)

/-- **The group `E_m` acts simply transitively on the `2^m` letters.** -/
theorem bijective_elementary_apply (m : ℕ) (i : Fin (2 ^ m)) :
    Function.Bijective fun a : ElementaryGroup m ↦ regularHom m a i := by
  have h : Function.Surjective fun a : ElementaryGroup m ↦ regularHom m a i := by
    induction m with
    | zero =>
      have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
      exact fun j ↦ ⟨1, Subsingleton.elim _ _⟩
    | succ m ih =>
      have h1 (u : ℤˣ) (a : ElementaryGroup m) (y) :
          regularHom (m + 1) ((a, u) : ElementaryGroup m × ℤˣ) y =
            permDiagonal m (regularHom m a, u) y :=
        congrArg (· y) (DFunLike.congr_fun (regularHom_succ m) _)
      intro j
      obtain ⟨i | i, rfl⟩ := (blocks m).surjective i <;>
        obtain ⟨j | j, rfl⟩ := (blocks m).surjective j <;> obtain ⟨a, rfl⟩ := ih i j
      · exact ⟨((a, 1) : ElementaryGroup m × ℤˣ), (h1 _ _ _).trans (permDiagonal_one_inl _ _)⟩
      · exact ⟨((a, -1) : ElementaryGroup m × ℤˣ),
          (h1 _ _ _).trans (permDiagonal_neg_one_inl _ _)⟩
      · exact ⟨((a, -1) : ElementaryGroup m × ℤˣ),
          (h1 _ _ _).trans (permDiagonal_neg_one_inr _ _)⟩
      · exact ⟨((a, 1) : ElementaryGroup m × ℤˣ), (h1 _ _ _).trans (permDiagonal_one_inr _ _)⟩
  exact (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨h, by rw [card_elementaryGroup, Nat.card_fin]⟩

/-! ### The exchange of the inner blocks -/

/-- The permutation of `2^{m+2}` letters, divided into four blocks of `2^m` letters, that exchanges
the second and the third block. -/
def innerSwap (m : ℕ) : Perm (Fin (2 ^ (m + 2))) :=
  (((blocks m).sumCongr (blocks m)).trans (blocks (m + 1))).permCongr
    (sumSumSumComm (Fin (2 ^ m)) (Fin (2 ^ m)) (Fin (2 ^ m)) (Fin (2 ^ m)))

section InnerSwap

variable {m : ℕ} (i : Fin (2 ^ m))

theorem innerSwap_apply (y) : innerSwap m (blocks (m + 1) ((blocks m).sumCongr (blocks m) y)) =
    blocks (m + 1) ((blocks m).sumCongr (blocks m) (sumSumSumComm _ _ _ _ y)) :=
  congrArg (fun y ↦ blocks (m + 1) ((blocks m).sumCongr (blocks m) (sumSumSumComm _ _ _ _ y)))
    (symm_apply_apply (((blocks m).sumCongr (blocks m)).trans (blocks (m + 1))) y)

@[simp] theorem innerSwap_inl_inl : innerSwap m (blocks (m + 1) (.inl (blocks m (.inl i)))) =
    blocks (m + 1) (.inl (blocks m (.inl i))) := innerSwap_apply (.inl (.inl i))

@[simp] theorem innerSwap_inl_inr : innerSwap m (blocks (m + 1) (.inl (blocks m (.inr i)))) =
    blocks (m + 1) (.inr (blocks m (.inl i))) := innerSwap_apply (.inl (.inr i))

@[simp] theorem innerSwap_inr_inl : innerSwap m (blocks (m + 1) (.inr (blocks m (.inl i)))) =
    blocks (m + 1) (.inl (blocks m (.inr i))) := innerSwap_apply (.inr (.inl i))

@[simp] theorem innerSwap_inr_inr : innerSwap m (blocks (m + 1) (.inr (blocks m (.inr i)))) =
    blocks (m + 1) (.inr (blocks m (.inr i))) := innerSwap_apply (.inr (.inr i))

end InnerSwap

/-- The homomorphism `(h₁, h₂, u) ↦ ((h₁, u), (h₂, u))`. -/
def splitDiagonal (m : ℕ) : (Perm (Fin (2 ^ m)) × Perm (Fin (2 ^ m))) × ℤˣ →*
    Perm (Fin (2 ^ (m + 1))) × Perm (Fin (2 ^ (m + 1))) where
  toFun p := (permDiagonal m (p.1.1, p.2), permDiagonal m (p.1.2, p.2))
  map_one' := Prod.ext (map_one (permDiagonal m)) (map_one (permDiagonal m))
  map_mul' p p' := Prod.ext (map_mul (permDiagonal m) (p.1.1, p.2) (p'.1.1, p'.2))
    (map_mul (permDiagonal m) (p.1.2, p.2) (p'.1.2, p'.2))

/-- The subgroup `Sym(2^m) × Sym(2^m) × ℤ/2` of `Sym(2^{m+1}) × ℤ/2 ⊆ Sym(2^{m+2})` is conjugate to
a subgroup of `Sym(2^{m+1}) × Sym(2^{m+1})`, by the exchange of the inner blocks. -/
theorem permDiagonal_permPair (m : ℕ) (p : (Perm (Fin (2 ^ m)) × Perm (Fin (2 ^ m))) × ℤˣ) :
    permDiagonal (m + 1) (permPair m p.1, p.2) =
      innerSwap m * permPair (m + 1) (splitDiagonal m p) * (innerSwap m)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  obtain ⟨⟨h₁, h₂⟩, u⟩ := p
  refine Equiv.ext fun y ↦ ?_
  obtain ⟨y | y, rfl⟩ := (blocks (m + 1)).surjective y <;>
    obtain ⟨y | y, rfl⟩ := (blocks m).surjective y <;>
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [splitDiagonal]

/-! ### Detection -/

/-- The group `Sym(1)` is trivial, and its classes are detected on `E_0`. -/
theorem eq_zero_of_groupRes_perm_one {n : ℕ} {x : H (classifyingSpace (Perm (Fin (2 ^ 0)))) n}
    (h : groupRes (regularHom 0) n x = 0) : x = 0 := by
  have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
  refine groupRes_injective_of_odd_index_range (regularHom 0) (regularHom_injective 0) ?_ n
    (h.trans (map_zero _).symm)
  rw [Subgroup.index_eq_one.mpr (Subsingleton.elim _ _)]
  exact odd_one

/-- A class of `Sym(2^{m+1})` that restricts to zero on `Sym(2^m) × Sym(2^m)` and on
`Sym(2^m) × ℤ/2` is zero. -/
theorem eq_zero_of_groupRes_permPair_of_permDiagonal {m n : ℕ}
    {x : H (classifyingSpace (Perm (Fin (2 ^ (m + 1))))) n}
    (h₁ : groupRes (permPair m) n x = 0) (h₂ : groupRes (permDiagonal m) n x = 0) : x = 0 := by
  refine groupRes_injective_of_odd_index_range _ (blockWreathHom_injective m)
    (odd_index_range_blockWreathHom m) n
    ((eq_zero_of_groupRes_wreath ?_ ?_).trans (map_zero _).symm)
  · rw [← groupRes_comp, blockWreathHom_comp_inl, h₁]
  · rw [← groupRes_comp]
    exact h₂

/-- If the classes of `G` are detected by two homomorphisms `φ₁`, `φ₂`, then the classes of `G × K`
are detected by `φ₁ × id` and `φ₂ × id`, for a finite group `K`. -/
theorem eq_zero_of_groupRes_prodMap_of_pair {G K A₁ A₂ : Type} [Group G] [Group K] [Finite K]
    [Group A₁] [Group A₂] (φ₁ : A₁ →* G) (φ₂ : A₂ →* G)
    (hφ : ∀ {n : ℕ} {x : H (classifyingSpace G) n},
      groupRes φ₁ n x = 0 → groupRes φ₂ n x = 0 → x = 0)
    {n : ℕ} {x : H (classifyingSpace (G × K)) n}
    (h₁ : groupRes (φ₁.prodMap (.id K)) n x = 0)
    (h₂ : groupRes (φ₂.prodMap (.id K)) n x = 0) : x = 0 := by
  let p₁ : Σ A : GrpCat.{0}, A →* G := ⟨GrpCat.of A₁, φ₁⟩
  let p₂ : Σ A : GrpCat.{0}, A →* G := ⟨GrpCat.of A₂, φ₂⟩
  refine eq_zero_of_groupRes_prodMap_of_family (I := {p // p = p₁ ∨ p = p₂}) (A := fun p ↦ p.1.1)
    (fun p ↦ p.1.2) (fun n x h ↦ hφ (h ⟨p₁, .inl rfl⟩) (h ⟨p₂, .inr rfl⟩)) ?_
  rintro ⟨_, rfl | rfl⟩
  · exact h₁
  · exact h₂

/-- **Detection for the symmetric group on `2^{m+1}` letters.** A class of `Hⁿ(Sym(2^{m+1}); 𝔽₂)`
that restricts to zero on the regular elementary abelian subgroup `E_{m+1}` and on
`Sym(2^m) × Sym(2^m)` is zero. This is Theorem 7.20 (1) of arXiv:2004.12350 for `p = 2`. -/
theorem eq_zero_of_groupRes_perm_two_pow (m : ℕ) :
    ∀ {n : ℕ} {x : H (classifyingSpace (Perm (Fin (2 ^ (m + 1))))) n},
      groupRes (regularHom (m + 1)) n x = 0 → groupRes (permPair m) n x = 0 → x = 0 := by
  induction m with
  | zero =>
    intro n x h₁ h₂
    refine eq_zero_of_groupRes_permPair_of_permDiagonal h₂ ?_
    refine eq_zero_of_groupRes_prodMap_of_family (I := Unit) (fun _ ↦ regularHom 0)
      (fun n x h ↦ eq_zero_of_groupRes_perm_one (h ())) fun _ ↦ ?_
    rw [← groupRes_comp, ← regularHom_succ]
    exact h₁
  | succ m ih =>
    intro n x h₁ h₂
    refine eq_zero_of_groupRes_permPair_of_permDiagonal h₂ ?_
    refine eq_zero_of_groupRes_prodMap_of_pair (regularHom (m + 1)) (permPair m) ih ?_ ?_
    · rw [← groupRes_comp]
      change groupRes ((permDiagonal (m + 1)).comp ((regularHom (m + 1)).prodMap (.id ℤˣ))) n x = 0
      rw [← regularHom_succ]
      exact h₁
    · rw [← groupRes_comp]
      change groupRes ((permDiagonal (m + 1)).comp ((permPair m).prodMap (.id ℤˣ))) n x = 0
      rw [groupRes_eq_of_conj (φ := (permPair (m + 1)).comp (splitDiagonal m)) (innerSwap m)
        (permDiagonal_permPair m), groupRes_comp, h₂, map_zero]

/-- **Detection for the iterated wreath product.** A class of `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2` that
restricts to zero on `𝒮_m × 𝒮_m` and on the subgroup `𝒮_m × ℤ/2` of the elements `(h, h) u` is
zero: Lemma 7.19 of arXiv:2004.12350 for the group `𝒮_m`. -/
theorem eq_zero_of_groupRes_iteratedWreath {m n : ℕ}
    {x : H (classifyingSpace (IteratedWreath (m + 1))) n}
    (h₁ : groupRes (SemidirectProduct.inl :
      IteratedWreath m × IteratedWreath m →* Wreath (IteratedWreath m)) n x = 0)
    (h₂ : groupRes (wreathDiagonal (IteratedWreath m)) n x = 0) : x = 0 :=
  eq_zero_of_groupRes_wreath (G := IteratedWreath m) h₁ h₂

end WreathTower

end TopComb
