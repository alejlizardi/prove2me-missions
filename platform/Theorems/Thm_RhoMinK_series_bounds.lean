import Definitions.Def_RhoMinK_Block

namespace RhoMinK

theorem series_bounds (k : ℕ) (B₁ B₂ : Blk k) (h₁ : IsBlock B₁) (h₂ : IsBlock B₂) :
    IsBlock (series B₁ B₂) ∧
    (∀ a b : ℕ, CPLe B₁ a → CLe B₂ b → CPLe (series B₁ B₂) (a + b - 1)) ∧
    (∀ c₁ c₂ L₁ L₂ : ℕ, CLe B₁ c₁ → CLe B₂ c₂ → LLe B₁ L₁ → LLe B₂ L₂ →
      LLe (series B₁ B₂) (max (max L₁ L₂) (max (c₁ + L₂ - 1) (c₂ + L₁ - 1)))) ∧
    (∀ ρ₁ ρ₂ L₁ L₂ : ℕ, RhoLe B₁ ρ₁ → RhoLe B₂ ρ₂ → LLe B₁ L₁ → LLe B₂ L₂ →
      RhoLe (series B₁ B₂) (max (max ρ₁ ρ₂) (L₁ + L₂ - 1))) := by sorry

end RhoMinK
