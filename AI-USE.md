# AI use and scope of review

The project grew out of an exploration of polynomial fitting. AI tools generated most of the mathematical derivation, the Lean 4 formalization, and the accompanying prose. OpenAI Codex assisted with preparation of the repository, the English exposition and the comparison run. This release does not claim that a human independently derived or checked every step.

Lean and the external checkers were run locally. The exported proof terms and the separately stated targets are described in [VERIFY.md](VERIFY.md). Repeated runs of different checkers on the same proof do not constitute separate mathematical discoveries. The checks do not establish historical priority or certify the exposition.

The scope is the fixed infinite sequence theorem, the all-moduli corollary and sharpness. The project makes no claim about a uniform bound for arbitrary finite tables or about the irrationality of Euler's constant.

## 中文说明

本项目源于对多项式拟合问题的探索。数学推导、Lean 4 形式化和说明文字主要由 AI 生成。OpenAI Codex 参与仓库整理、英文稿和命题比对。多个检查器在本地核验同一份形式证明，不能据此认定已有外部同行评审、确认文献优先权或保证文字稿的每个细节正确。欢迎独立复核命题、证明和参考文献。
