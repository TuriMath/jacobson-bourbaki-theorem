import Mathlib

/-!
# Jacobson–Bourbaki theorem: statement A (Noether)

Source: L. Kadison, "Depth three towers and Jacobson–Bourbaki correspondence",
arXiv:0706.1215, §6, opening paragraph (field version, Jacobson 1944).

Choices:
* `End(E)` = `AddMonoid.End E`, all additive endomorphisms of `E` (the quote's `End E_ℤ`),
  multiplication = composition.
* `λ(a)` = `AddMonoid.End.mulLeft a`, i.e. `x ↦ a * x`.
* "finite dimensional over λ(E)": `End(E)` is a left `E`-space via `a · r = λ(a) ∘ r`. A subring
  containing `λ(E)` is closed under this action, so it is an `E`-subspace, and it is
  finite-dimensional iff it is spanned by finitely many of its elements. `IsFinDimOver` says exactly
  that, with the action written out as `λ(c) * b`, so no module instance on `AddMonoid.End E` is
  needed.
* `End E_F` for a subfield `F` = the additive maps that are `F`-linear: `f (c * x) = c * f x`
  for `c ∈ F`.
* `End _R E` (the commutant of `R`, inside `λ(E)` ≅ `E`) = the `a ∈ E` with
  `r (a * x) = a * r x` for all `r ∈ R`, i.e. `λ(a) ∘ r = r ∘ λ(a)`.
* "finite codimension" of `F` in `E` = `FiniteDimensional F E`.
* `E : Type u` arbitrary field, any characteristic, possibly infinite.
* The dimension equality (dim = index) is not in the quote's claim and not in the issue's scope.
-/

namespace TuriMath.JacobsonBourbaki.A

universe u

/-- `λ(a)`: left multiplication by `a`, as an additive endomorphism of `E`. -/
def lam {E : Type u} [Field E] (a : E) : AddMonoid.End E := AddMonoid.End.mulLeft a

/-- `End E_F`: the additive endomorphisms of `E` that are `F`-linear. -/
def EndOver {E : Type u} [Field E] (F : Subfield E) : Set (AddMonoid.End E) :=
  {f | ∀ c ∈ F, ∀ x : E, f (c * x) = c * f x}

/-- `End _R E`: the elements `a ∈ E` whose multiplication `λ(a)` commutes with every `r ∈ R`. -/
def fixedBy {E : Type u} [Field E] (R : Set (AddMonoid.End E)) : Set E :=
  {a | ∀ r ∈ R, ∀ x : E, r (a * x) = a * r x}

/-- `R` is finite dimensional as a left `E`-space (action `a · r = λ(a) * r`): finitely many
elements of `R` span all of `R`. -/
def IsFinDimOver {E : Type u} [Field E] (R : Set (AddMonoid.End E)) : Prop :=
  ∃ s : Finset (AddMonoid.End E), (↑s : Set (AddMonoid.End E)) ⊆ R ∧
    ∀ r ∈ R, ∃ c : AddMonoid.End E → E, r = ∑ b ∈ s, lam (c b) * b

/-- **Jacobson–Bourbaki correspondence** (fields).

Mapping from the source quote:
* "subfields F of finite codimension in a field E" — `F : Subfield E`, `FiniteDimensional F E`.
* "their linear endomorphism rings End E_F" — `EndOver F`, which (part 1) is the carrier of a
  subring of `AddMonoid.End E` (= `End E_ℤ`).
* "A subring of End E_F … characterized by containing λ(E)" — `∀ a, lam a ∈ R`.
* "and being finite dimensional over this" — `IsFinDimOver R`.
* Part 1 (`End E_F` is such a subring): contains every `lam a`, and `IsFinDimOver (EndOver F)`.
* "the inverse correspondence associates to such a subring R … the subfield End _R E" —
  `fixedBy R`; part 2 asserts it is the carrier of a subfield `F` with `FiniteDimensional F E`.
* "The correspondences are inverse to one another" — `fixedBy (EndOver F) = F` (part 1) and
  `EndOver F = R` for `F = fixedBy R` (part 2).
* "may be extended to division rings" — out of scope (issue: field version only). -/
def Statement : Prop :=
  ∀ (E : Type u) [Field E],
    (∀ F : Subfield E, FiniteDimensional F E →
      (∃ R : Subring (AddMonoid.End E), (R : Set (AddMonoid.End E)) = EndOver F) ∧
      (∀ a : E, lam a ∈ EndOver F) ∧
      IsFinDimOver (EndOver F) ∧
      fixedBy (EndOver F) = (F : Set E)) ∧
    (∀ R : Subring (AddMonoid.End E), (∀ a : E, lam a ∈ R) →
      IsFinDimOver (R : Set (AddMonoid.End E)) →
      ∃ F : Subfield E, (F : Set E) = fixedBy (R : Set (AddMonoid.End E)) ∧
        FiniteDimensional F E ∧
        EndOver F = (R : Set (AddMonoid.End E)))

/-! ## Sanity section

Part 1 hypothesis (`FiniteDimensional F E`) holds for `F = ⊤` in any field.
Part 2 hypotheses (`λ(E) ⊆ R`, `IsFinDimOver R`) hold together for `R = λ(E)` in any field. -/

section Sanity

example (E : Type) [Field E] : FiniteDimensional (⊤ : Subfield E) E := by
  refine ⟨⟨{1}, ?_⟩⟩
  ext x
  simp only [Finset.coe_singleton, Submodule.mem_top, iff_true]
  rw [Submodule.mem_span_singleton]
  exact ⟨⟨x, trivial⟩, by simp [Subfield.smul_def]⟩

/-- `λ(E)` as a subring of `AddMonoid.End E` (used only in the sanity check). -/
def lamSubring (E : Type u) [Field E] : Subring (AddMonoid.End E) where
  carrier := Set.range lam
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext x; exact mul_assoc a b x⟩
  one_mem' := ⟨1, by ext x; exact one_mul x⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by ext x; exact add_mul a b x⟩
  zero_mem' := ⟨0, by ext x; simp [lam]⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by ext x; simp [lam]⟩

example (E : Type) [Field E] :
    (∀ a : E, lam a ∈ lamSubring E) ∧
      IsFinDimOver ((lamSubring E : Subring (AddMonoid.End E)) : Set (AddMonoid.End E)) := by
  refine ⟨fun a => ⟨a, rfl⟩, {1}, ?_, ?_⟩
  · intro r hr
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hr
    exact hr ▸ (lamSubring E).one_mem
  · rintro _ ⟨a, rfl⟩
    exact ⟨fun _ => a, by simp⟩

end Sanity

end TuriMath.JacobsonBourbaki.A
