# 五个二元 de Bruijn 覆盖阵列

梁家聪（Jiacong Liang）署名研究稿，版本 1.0，2026 年 12 月 2 日。

中文论文见 `paper-zh.pdf`，英文论文见 `paper-en.pdf`。两份 PDF 的定理、表格、图和附带数组对应。论文源码在 `paper` 目录。对比文献及优先权证据的使用方法见 `查新与署名.md`。稿件披露了 AI 在研究中的实际贡献。

## 结果

| 窗口 | 半径 | 本文阵列 | 面积 | 同参数文献实例 |
| --- | ---: | --- | ---: | ---: |
| 2 × 5 | 1 | 29 × 5 | 145 | 396 |
| 2 × 5 | 2 | 8 × 5 | 40 | 57 |
| 2 × 6 | 1 | 101 × 6 | 606 | 1170 |
| 2 × 6 | 2 | 19 × 6 | 114 | 156 |
| 2 × 7 | 2 | 40 × 7 | 280 | 506 |

五个面积都是无约束问题的上界。对最后一例，加上“每个水平七位窗口都是指定循环汉明码的码字”的条件，本文证明允许任意矩形周期时仍需要至少 40 行，列数为 7 的倍数，故最小面积恰为 280。

## 一键复核

需要 Python 3.10 或更新版本，以及项目文件 `lean-toolchain` 指定的 Lean 4.19.0 和 Lake。证明只用 Lean 标准库。从解压目录运行以下命令。若使用自行安装的工具链，可将环境变量 `LEAN_BIN` 指向它的 `bin` 目录。

```sh
python reproduce.py
```

脚本从源码构建、打印公理依赖、在新内核环境中重放安全声明，并检查数组证书、数字表和独立距离计算。公开的主要定理仅使用 Lean 标准逻辑中的公理。独立检查使用 Python 标准库。

| 论文结论 | Lean 声明 | 位置 |
| --- | --- | --- |
| 任意行数的码字组覆盖判据 | `private_product_iff` | `Formal/Product.lean` |
| 读取起点与位旋转相符 | `phase_bit` | `Formal/Geometry.lean` |
| 40 个码字对轨道与 40 行构造 | `keyStats`、`productHits`、`sharpH` | `Formal/Hamming.lean` |
| 任意周期矩形的下界和达到下界的格点阵列 | `rectangle_lower`、`rectangle_sharp` | `Formal/Rectangle.lean` |
| 五组精确覆盖半径与局部约束最小面积 | `exact_radii`、`exact_local_area` | `TorusCover.lean` |
| 四个搜索数组的面积与覆盖证书 | `areaN5R1` 等 | `Formal/N5R1.lean` 等 |

`verification.txt` 记录从无编译缓存的副本实际重建和重放的输出。`validation.json` 列出每个最近距离的精确频数及 40 次删行反例测试。`SHA256SUMS.txt` 给出交付文件的 SHA-256。查新数据的查询链接和返回条目保存在 `literature-index.json`。

## 数据及构造

`arrays.json` 保存所有行字，按物理行自上而下排列。一行的最低位代表最左边第 0 列，首尾行和首尾列相邻。`build_hamming.py` 从七位码的有序对轨道重建主例。`make_tables.py` 可从 JSON 再生成四个搜索实例的 Lean 定位证书。已有证书可以直接检查。

`search.cpp` 是寻找另四个数组的 C++20 程序。五个实例的验证均不依赖随机数。若要重跑发现过程，使用 JSON 中的重启次数和种子。以下命令示范 19 × 6 实例。

```sh
g++ -std=c++20 -O3 -march=native search.cpp -o search
./search 6 2 19 65 694 result.txt
```

该次交付环境重跑四个种子都产生与清单相同的行序列。更换标准库后随机搜索轨迹可能改变。

## 论文排版

用 XeLaTeX 各运行两次，或在 `paper` 内执行 `tectonic paper-en.tex` 和 `tectonic paper-zh.tex`。排版源码可使用 SimSun 或 Fandol 字体，PDF 中已嵌入所用的主要正文字体。图中的 280 个格子由 `paper/draw.py` 从原始行字绘制。重新生成图和行字表时需要 ReportLab。
