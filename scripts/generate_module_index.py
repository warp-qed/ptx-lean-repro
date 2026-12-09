from pathlib import Path
import json,re,hashlib,posixpath,argparse
ROOT=Path(__file__).resolve().parents[1]
SOURCE_ROOTS=('Common','Frontend','Kernels','Tests')
ROOT_FILES=('Common.lean','Frontend.lean','Kernels.lean','Tests.lean','Audit.lean')
def imports(path):
 deps=[]
 for line in path.read_text(encoding='utf-8').splitlines():
  match=re.match(r'^(?:(?:public|private) )?import +(.*)$',line)
  if match:deps.extend(match[1].split('--',1)[0].split())
 return deps

def layer(module):
 if module=='Common.PTX' or module.startswith('Common.PTX.'):return 'model'
 if module=='Common.Proof' or module.startswith('Common.Proof.'):return 'shared_proof'
 if module.startswith('Common'):return 'shared_mathematics'
 if module.startswith('Frontend'):return 'frontend'
 if module.startswith('Kernels'):return 'kernel'
 if module.startswith('Tests'):return 'test'
 return 'audit'

def generate():
 inventory=json.loads((ROOT/'References/model-inventory.json').read_text(encoding='utf-8'))
 files=[p for d in SOURCE_ROOTS for p in (ROOT/d).rglob('*.lean')]+[ROOT/n for n in ROOT_FILES]
 entries={}
 for path in files:
  relative=path.relative_to(ROOT).as_posix();module='.'.join(Path(relative).with_suffix('').parts)
  entries[module]={'module':module,'path':relative,'imports':imports(path),'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'layer':layer(module)}
 reachable=set()
 def visit(module):
  if module in reachable or module not in entries:return
  reachable.add(module)
  for dep in entries[module]['imports']:visit(dep)
 for module in inventory['runtime_roots']:visit(module)
 for module,entry in entries.items():entry['runtime_root_reachable']=module in reachable
 assert not any(e['runtime_root_reachable'] and e['layer']=='shared_proof' for e in entries.values())
 inventory['modules']=[entries[m] for m in sorted(entries)]
 inventory['scope']='Current module paths, imports, source hashes and architectural layers; source indexing and runtime reachability do not certify semantics'
 output={'References/model-inventory.json':json.dumps(inventory,ensure_ascii=False,indent=2)+'\n'}
 descriptions={
  'Common/PTX':('# 公共 PTX 模型','这里定义公共程序、局部执行、事件图和一致性。构造定义所需的底层安全引理可以与定义同处；使用侧的共享推导放在 [Common/Proof](../Proof/README.md)。目录归属不表示已接入最终 Consistent；具体接入与限制见 [状态](../../Docs/STATUS.md)。'),
  'Common/Proof':('# 公共证明引理','这里放所有 Kernel 可复用、且不包含固定 Kernel 布局或规约的推导。模型定义来自 [Common/PTX](../PTX/README.md)。Correspondence 中的替代表达和双向证明用于语义审核，不是第二套执行器或一致性公理。')}
 for directory,(title,intro) in descriptions.items():
  groups={}
  for entry in entries.values():
   if entry['path'].startswith(directory+'/'):
    category=posixpath.dirname(entry['path'][len(directory)+1:]) or '入口'
    groups.setdefault(category,[]).append(entry)
  lines=[title,'',intro,'','本索引由 `scripts/generate_module_index.py` 从实际文件生成；统一结构检查验证其同步状态。','']
  for category,group in sorted(groups.items()):
   lines+=['## '+category,'']
   for entry in sorted(group,key=lambda x:x['path']):
    relative=posixpath.relpath(entry['path'],directory)
    lines.append('- ['+Path(entry['path']).name+']('+relative+')')
   lines.append('')
  output[directory+'/README.md']='\n'.join(lines)
 return output

def main():
 parser=argparse.ArgumentParser(description='Generate/check current source layers and module navigation, without running Lean.')
 parser.add_argument('--check',action='store_true');args=parser.parse_args();output=generate();stale=[]
 for name,text in output.items():
  path=ROOT/name
  if args.check:
   if not path.is_file() or path.read_text(encoding='utf-8')!=text:stale.append(name)
  else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text,encoding='utf-8',newline='\n')
 if stale:raise SystemExit('Stale module inventory/navigation: '+', '.join(stale))
 print('Current module inventory and model/proof navigation: '+('match' if args.check else 'generated'))
if __name__=='__main__':main()
