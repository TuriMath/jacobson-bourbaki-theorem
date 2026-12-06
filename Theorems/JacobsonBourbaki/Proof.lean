import Theorems.JacobsonBourbaki.Equiv

/-!
# Jacobson–Bourbaki: the proof (Euler)

Strategy (Jacobson 1944, via the density theorem):
* Part 1: `F`-linear maps on a finite-dimensional `F`-space `E` are spanned over `E` by the
  coordinate functionals of a basis; and an `a ∉ F` is separated from `F` by an `F`-functional.
* Part 2: `E` is a simple `R`-module (it contains `λ(E)`), `End_R E = λ(F_R)` (Schur), and Mathlib's
  `jacobson_density` makes every `F_R`-linear map locally an element of `R`. Counting dimensions
  with the finite `E`-spanning set of `R` gives `[E : F_R] < ∞`, and then `End_{F_R} E = R`.
-/

universe u

namespace TuriMath.JacobsonBourbaki

open scoped BigOperators

section Part2

variable {E : Type u} [Field E] (R : Subring (AddMonoid.End E))

theorem fixedBy_isSubfield : B.IsSubfieldSet (A.fixedBy (R : Set (AddMonoid.End E))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _ x; simp
  · intro r _ x; simp
  · intro a ha b hb r hr x
    rw [add_mul, map_add, ha r hr x, hb r hr x, add_mul]
  · intro a ha r hr x
    rw [neg_mul, map_neg, ha r hr x, neg_mul]
  · intro a ha b hb r hr x
    rw [mul_assoc, ha r hr, hb r hr x, mul_assoc]
  · intro a ha hne r hr x
    have h := ha r hr (a⁻¹ * x)
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem isSimple (hlam : ∀ a : E, A.lam a ∈ R) : IsSimpleModule R E := by
  have hnt : Nontrivial (Submodule R E) := ⟨⟨⊥, ⊤, fun h => by
    have : (1 : E) ∈ (⊥ : Submodule R E) := h ▸ Submodule.mem_top
    simp at this⟩⟩
  refine { toNontrivial := hnt, eq_bot_or_eq_top := fun N => ?_ }
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).1 hN
    rw [eq_top_iff]
    intro y _
    have := N.smul_mem (⟨A.lam (y / x), hlam _⟩ : R) hxN
    convert this using 1
    show y = (y / x) * x
    field_simp

/-- Density: an additive map that is linear over `F_R` agrees on a finite set with an element of `R`. -/
theorem density (hlam : ∀ a : E, A.lam a ∈ R) (f : E →+ E)
    (hf : ∀ c ∈ A.fixedBy (R : Set (AddMonoid.End E)), ∀ x : E, f (c * x) = c * f x)
    (s : Finset E) : ∃ r ∈ R, ∀ m ∈ s, f m = r m := by
  have := isSimple R hlam
  -- Schur: every `R`-endomorphism of `E` is multiplication by an element of `F_R`
  have key : ∀ d : Module.End R E, ∀ m : E, f (d m) = d (f m) := by
    intro d m
    have hd : ∀ y : E, d y = y * d 1 := by
      intro y
      have := d.map_smul (⟨A.lam y, hlam y⟩ : R) 1
      have h : d (y * 1) = y * d 1 := this
      rwa [mul_one] at h
    have hmem : d 1 ∈ A.fixedBy (R : Set (AddMonoid.End E)) := by
      intro r hr x
      have h1 := d.map_smul (⟨r, hr⟩ : R) x
      have h2 : r (d 1 * x) = d (r x) := by
        rw [mul_comm, ← hd x]; exact h1.symm
      rw [h2, hd]; ring
    rw [hd m, hd (f m), mul_comm, hf _ hmem m, mul_comm]
  let f' : Module.End (Module.End R E) E :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun d m => key d m }
  obtain ⟨r, hr⟩ := jacobson_density f' s
  exact ⟨r, r.2, fun m hm => hr m hm⟩

theorem exists_linear_ext (F : Subfield E) (s : Finset E)
    (hs : LinearIndependent F (fun i : s => (i : E))) (y : E → E) :
    ∃ f : E →ₗ[F] E, ∀ x ∈ s, f x = y x := by
  let b := Module.Basis.span hs
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (b.constr F (fun i : s => y i))
  refine ⟨f, fun x hx => ?_⟩
  have h1 := congrArg (fun g => g (b ⟨x, hx⟩)) hf
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis] at h1
  rw [Module.Basis.span_apply] at h1
  exact h1

theorem part2 (hlam : ∀ a : E, A.lam a ∈ R) (hfd : A.IsFinDimOver (R : Set (AddMonoid.End E))) :
    ∃ F : Subfield E, (F : Set E) = A.fixedBy (R : Set (AddMonoid.End E)) ∧
      FiniteDimensional F E ∧ A.EndOver F = (R : Set (AddMonoid.End E)) := by
  obtain ⟨F, hF⟩ := (subfield_iff _).1 (fixedBy_isSubfield R)
  have hmem : ∀ c : E, c ∈ F ↔ c ∈ A.fixedBy (R : Set (AddMonoid.End E)) := fun c => by
    rw [← SetLike.mem_coe, hF]
  obtain ⟨k, g, hg, hspan⟩ := (finDim_iff _).1 hfd
  -- every additive `F`-linear map is locally an element of `R`
  have dens : ∀ f : E →+ E, (∀ c ∈ F, ∀ x : E, f (c * x) = c * f x) → ∀ s : Finset E,
      ∃ r ∈ R, ∀ m ∈ s, f m = r m := fun f hf s =>
    density R hlam f (fun c hc => hf c ((hmem c).2 hc)) s
  have hfin : FiniteDimensional F E := by
    classical
    have hrank : Module.rank F E ≤ k := by
      refine rank_le fun s hs => ?_
      have surj : ∀ y : s → E, ∃ c : Fin k → E, ∀ i : s, ∑ j, c j * g j i = y i := by
        intro y
        obtain ⟨f, hf⟩ := exists_linear_ext F s hs (fun x => if h : x ∈ s then y ⟨x, h⟩ else 0)
        obtain ⟨r, hrR, hr⟩ := dens f.toAddMonoidHom (fun c hc x => by
          have := f.map_smul (⟨c, hc⟩ : F) x
          simpa [Subfield.smul_def] using this) s
        obtain ⟨c, hc⟩ := hspan r hrR
        refine ⟨c, fun i => ?_⟩
        calc ∑ j, c j * g j i = r i := (hc i).symm
          _ = f i := (hr i i.2).symm
          _ = y i := by simp [hf i i.2]
      let M : Matrix s (Fin k) E := fun i j => g j i
      have hsurj : Function.Surjective (Matrix.mulVecLin M) := by
        intro y
        obtain ⟨c, hc⟩ := surj y
        refine ⟨c, funext fun i => ?_⟩
        show ∑ j, g j (i : E) * c j = y i
        rw [← hc i]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have := LinearMap.finrank_le_finrank_of_surjective hsurj
      simpa using this
    have : Module.rank F E < Cardinal.aleph0 :=
      lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0
    exact Module.rank_lt_aleph0_iff.1 this
  refine ⟨F, hF, hfin, ?_⟩
  have hlin : ∀ r ∈ R, ∀ c ∈ F, ∀ x : E, r (c * x) = c * r x :=
    fun r hr c hc x => (hmem c).1 hc r hr x
  ext f
  constructor
  · intro hf
    classical
    have := hfin
    let b := Module.finBasis F E
    obtain ⟨r, hrR, hr⟩ := dens f hf (Finset.univ.image b)
    let fl : E →ₗ[F] E :=
      { toFun := f, map_add' := f.map_add,
        map_smul' := fun c x => by simpa [Subfield.smul_def] using hf c c.2 x }
    let rl : E →ₗ[F] E :=
      { toFun := r, map_add' := r.map_add,
        map_smul' := fun c x => by simpa [Subfield.smul_def] using hlin r hrR c c.2 x }
    have : fl = rl := b.ext fun i => hr (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hfr : f = r := AddMonoidHom.ext fun x => congrArg (fun g : E →ₗ[F] E => g x) this
    exact hfr ▸ hrR
  · intro hr c hc x
    exact hlin f hr c hc x

end Part2

section Part1

variable {E : Type u} [Field E] (F : Subfield E)

theorem endOver_isSubring : B.IsSubringEnd (B.EndOver (F : Set E)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c _ x; simp
  · intro c _ x; rfl
  · intro f hf g hg c hc x
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf c hc, hg c hc, mul_add]
  · intro f hf c hc x
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hf c hc, mul_neg]
  · intro f hf g hg c hc x
    show f (g (c * x)) = c * f (g x)
    rw [hg c hc, hf c hc]

theorem lam_mem_endOver (a : E) : A.lam a ∈ A.EndOver F := by
  intro c _ x
  show a * (c * x) = c * (a * x)
  exact mul_left_comm _ _ _

/-- coordinate functional of a basis, as an additive endomorphism of `E` -/
def coordHom {ι : Type*} (b : Module.Basis ι F E) (i : ι) : E →+ E where
  toFun x := ((b.repr x i : F) : E)
  map_zero' := by simp
  map_add' x y := by simp

theorem coordHom_mem {ι : Type*} (b : Module.Basis ι F E) (i : ι) :
    coordHom F b i ∈ B.EndOver (F : Set E) := by
  intro c hc x
  have := congrArg (fun v : F => (v : E)) ((b.repr.map_smul (⟨c, hc⟩ : F) x) ▸ rfl :
    b.repr ((⟨c, hc⟩ : F) • x) i = ((⟨c, hc⟩ : F) • b.repr x) i)
  simpa [coordHom, Subfield.smul_def] using this

theorem finDim_endOver (hFD : FiniteDimensional F E) :
    A.IsFinDimOver (A.EndOver F) := by
  refine (finDim_iff _).2 ?_
  let b := Module.finBasis F E
  refine ⟨_, fun i => coordHom F b i, fun i => coordHom_mem F b i, ?_⟩
  intro f hf
  refine ⟨fun i => f (b i), fun x => ?_⟩
  have hx : x = ∑ i, (b.repr x i : F) • b i := (b.sum_repr x).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hf (b.repr x i) (b.repr x i).2 (b i)
  simp only [Subfield.smul_def, smul_eq_mul]
  refine this.trans ?_
  exact mul_comm _ _

theorem fixedBy_endOver (hFD : FiniteDimensional F E) :
    A.fixedBy (A.EndOver F) = (F : Set E) := by
  ext a
  constructor
  · intro ha
    by_contra hna
    -- separate `a` from the line `F · 1` by an `F`-linear functional
    have hnot : a ∉ Submodule.span F {(1 : E)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      have : a = (c : E) := by simpa [Subfield.smul_def] using hc.symm
      exact hna (this ▸ c.2)
    obtain ⟨φ, hφa, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have h1 : φ 1 = 0 := by
      have : φ 1 ∈ Submodule.map φ (Submodule.span F {(1 : E)}) :=
        ⟨1, Submodule.subset_span rfl, rfl⟩
      rw [hφ] at this
      simpa using this
    let r : E →+ E :=
      { toFun := fun x => ((φ x : F) : E)
        map_zero' := by simp
        map_add' := fun x y => by simp }
    have hr : r ∈ A.EndOver F := fun c hc x => by
      have := φ.map_smul (⟨c, hc⟩ : F) x
      show ((φ (c * x) : F) : E) = c * ((φ x : F) : E)
      simpa [Subfield.smul_def] using congrArg (fun v : F => (v : E)) this
    have := ha r hr 1
    have e1 : r (a * 1) = (φ a : E) := by simp [r]
    have e2 : a * r 1 = 0 := by simp [r, h1]
    have hh : (φ a : E) = 0 := e1.symm.trans (this.trans e2)
    exact hφa (Subtype.ext hh)
  · intro ha f hf x
    exact hf a ha x

end Part1

theorem main : A.Statement.{u} := by
  intro E _
  refine ⟨fun F hF => ⟨?_, lam_mem_endOver F, finDim_endOver F hF, fixedBy_endOver F hF⟩, ?_⟩
  · exact (subring_iff (A.EndOver F)).1 (endOver_isSubring F)
  · intro R hlam hfd
    exact part2 R hlam hfd

end TuriMath.JacobsonBourbaki
