"""Assemble a four-volume edition with local destinations. Run after build.py.
Tested on Windows with Microsoft YaHei, ReportLab and pypdf 6.21.4.
"""
from pathlib import Path
from io import BytesIO
from collections import Counter
import os,re
from reportlab.pdfgen import canvas
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.lib.colors import HexColor
from pypdf import PdfReader,PdfWriter
from pypdf.generic import ArrayObject,DictionaryObject,NameObject,NumberObject,FloatObject
from pypdf.constants import PageLabelStyle as Sl
home=Path(__file__).resolve().parent
F=Path(os.environ.get('WINDIR','C:/Windows'))/'Fonts'
for face,f in [('regular','msyh.ttc'),('bold','msyhbd.ttc')]:
    fm.registerFont(TTFont(face,str(F/f)))
roman=['','I','II','III','IV']
books=['','volume','volume-ii','volume-iii','volume-iv']
zt=['','代表族、联合可行性与最优压缩','联合可行性、容量结构与最优组合','统计代表、在线策略与动态系统','无限系统、有效恢复与计算复杂度']
et=['','Representative Families, Joint Feasibility and Optimal Compression','Joint Feasibility, Capacity Structure and Optimal Composition','Statistical Representatives, Online Strategies and Dynamical Systems','Infinite Systems, Effective Recovery and Computational Complexity']
zhname='《资源分配与匹配》四卷合订本'
ename='Resource Allocation and Matching - Volumes I-IV'
inks=['#152F44','#00675E','#914423','#165B71','#315B85']
muted='#4B6372'; grey='#C6D3DB'; ink=inks[0]
spans=[
('如何证明一行不能删？','When is a row indispensable?',1,'thm:cells',2,'an:groups'),
('局部最短能否同时实现？','Can local minima coexist?',1,'net:tree',2,'an:main'),
('两次故障由谁分别见证？','Who avoids both failure names?',1,'net:hardness',2,'rep:hard'),
('如何在消元时留下制胜策略？','How can elimination protect a strategy?',1,'prop:jnt-rank',3,'crit:finite'),
('完整方案能否用旧边重新组装？','May we reconstruct a new row?',2,'rep:collapse',3,'act:five'),
('精确总量比可行性贵多少？','What is the cost of exact totals?',1,'thm:jnt-ladder-mass',3,'sus:threshold'),
('换原权和放宽误差有什么区别？','New input weights or relaxed accuracy?',3,'sus:line',3,'sus:sensitive'),
('一次询问能否保证停机？','Can even one call be implemented?',1,'thm:oracle',4,'th:twoedges'),
('何时允许回读原件？','When may we reread the original?',3,'trade:joint',4,'index:all'),
('最短的表也最省索引吗？','Do shortest tables minimize the index?',1,'prop:bits',4,'sub:bridge')]
spans[2]=('两个故障名能否由同一行避开？',)+spans[2][1:]
spans+=[
('删单后谁还要辨认原号？','Who must recognize a discarded order?',1,'vfour:one',4,'cap:five'),
('实存表能否支撑长期策略？','Can one table serve indefinitely?',3,'vfour:three',4,'cap:trim')]
concepts=[
('原行','Original row','可以按原编号执行的完整方案。卷四的一份候选可以是待延拓的预排。','A complete assignment with its identity. A candidate in IV can instead be a booking that still needs an extension.'),
('情境','Scenario','已知的需求、失效与历史共同决定本次哪些行可用。','A demand, failures and a history, as appropriate. Together they determine the eligible rows.'),
('支撑','Support','在统计问题中，支撑是重赋正权的原行集。卷一的故障支撑另指一行使用的故障名。','In a weighted table, rows of positive mass. The failure support of a row in I is the set of failure names it uses.'),
('投影','Projection','只看指定位置，再按实际身份去重。全表相同用量不一定给出相同的局部记录。','Restrict each row to selected positions and remove duplicates by identity. Load counts alone need not identify local records.'),
('原价与原权','Cost and weight','执行一行支付原价。统计查询累加留存行的新权，验收标准由原权决定。','A row costs its original price to execute. The new weights must reproduce the totals determined by the original weights.'),
('因果策略','Causal strategy','决定只依赖已见前缀。原历史的核账范围可以比这套策略实际走过的历史更大。','A decision depends on the observed prefix. An audit may cover histories the chosen strategy will never visit.'),
('安全表','Safe table','有限合法表，覆盖所有例外目标，且每个已用输入的主人都出现在积列。表内各行须共存。','A finite legal table covering all exceptional targets and every owner of a used input. Its rows must coexist.'),
('索引状态','Index state','给定原件后额外存储的信息。比较读取成本时，还要固定允许的探测次数。','Information stored alongside the original input. Access costs depend on the number of probes allowed.')]
def build(zh):
    def tr(a,b):return a if zh else b
    docs={};labels={};starts={};labelmap={};ends={};off=6
    for i in range(1,5):
        p=home/f'V{i}'/(books[i]+tr('-zh','')+'.pdf')
        r=docs[i]=PdfReader(p);labels[i]=r.page_labels
        starts[i]=off;off+=len(r.pages);ends[i]=off-1
        if i<4 and off%2:off+=1
        f=home/'build'/(str(i)+tr('z','e'))/(p.stem+'.aux')
        labelmap[i]={k:(s,j) for k,s,j in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{([^}]+)\}',f.read_text('utf8'))}
    W,H=map(float,docs[1].pages[0].mediabox[2:])
    f=BytesIO();c=canvas.Canvas(f,pagesize=(W,H));links=[]
    def text(x,y,txt,size=11,color=ink,bold=False,r=False):
        c.setFillColor(HexColor(color));ft='bold' if bold else 'regular'
        assert (x if r else x+fm.stringWidth(txt,ft,size))<=W-23,txt
        c.setFont(ft,size)
        (c.drawRightString if r else c.drawString)(x,H-y,txt)
    def lines(x,y,txt,limit,size=10,step=16,color=ink):
        s='';buf=[]
        for u in re.findall(r'[A-Za-z0-9.,\-]+|.',txt):
            if fm.stringWidth(s+u,'regular',size)>limit:
                if u in '。，？：）':buf.append(s[:-1]);s=s[-1]
                else:buf.append(s);s=''
            s=(s+u).lstrip()
        buf.append(s)
        for j,t in enumerate(buf):text(x,y+j*step,t,size,color)
        return y+step*(len(buf)-1)
    def ln(x,y,x2,y2,col=grey,width=.6):
        c.setLineWidth(width);c.setStrokeColor(HexColor(col));c.line(x,H-y,x2,H-y2)
    def jump(page,x,y,x2,y2,j):
        links.append((page-1,[x,H-y2,x2,H-y],j))
    def h(pg,title,hint):
        text(44,44,tr('资源分配与匹配','RESOURCE ALLOCATION AND MATCHING'),9,inks[1],True)
        text(W-44,44,tr('四卷合订本','COLLECTED VOLUMES'),9,muted,r=True)
        ln(44,55,W-44,55,inks[1])
        text(44,98,title,21,ink,True)
        lines(44,122,hint,W-88,9.4,14,muted)
        ln(44,H-48,W-44,H-48)
        text(44,H-30,'QingCaiA     /     0.4.2',8,muted)
        text(W-44,H-30,'0'+str(pg),9,inks[1],True,True)
    title=tr(zhname,ename)
    text(44,51,'QingCaiA',13,ink,True)
    text(W-44,51,tr('数学专著　／　四卷修订本 0.4.2','FOUR-VOLUME REVISION   /   0.4.2'),9,muted,r=True)
    ln(44,66,W-44,66,ink,1.1)
    if zh:
        text(42,152,'资源分配与匹配',37,ink,True)
        text(45,190,'Resource Allocation and Matching',15,inks[1])
        text(45,232,'第一卷至第四卷',15,ink,True)
    else:
        text(43,138,'Resource Allocation',32,ink,True)
        text(43,183,'and Matching',32,ink,True)
        text(44,225,'Volumes I–IV',16,inks[1],True)
    for j in range(4):
        xx=44+j*102.5
        col=inks[j+1]
        for a in range(4):
            for b in range(4):
                x=xx+11+24*a;y=304+41*b
                if b<3:
                    for m in range(4):
                        selected=(m==(a+[1,3,2,0][(b+j)%4])%4)
                        ln(x,y,xx+11+24*m,y+41,col if selected else '#DFE7EB',1.5 if selected else .36)
        for a in range(4):
            for b in range(4):
                c.setFillColor(HexColor(col));c.circle(xx+11+24*a,H-(304+41*b),2.55,fill=1,stroke=0)
        text(xx+8,455,roman[j+1],11,col,True)
        jump(1,xx,288,xx+98,464,starts[j+1])
    for j,(a,b) in enumerate([('总目录','Contents'),('跨卷对读','Reading across volumes'),('术语对照','Terminology')]):
        y=539+34*j
        ln(44,y-20,W-44,y-20)
        text(44,y,tr(a,b),11,ink,True);text(W-44,y,'0'+str(j+2),11,inks[1],True,True)
        jump(1,44,y-20,W-44,y+7,j+1)
    text(44,655,tr('2027 年 1 月','January 2027'),9,muted)
    text(W-44,655,tr('符号速查     05–06','Notation     05–06'),10,inks[1],True,True)
    jump(1,W-200,630,W-44,669,4)
    c.showPage()

    h(2,tr('总目录','Contents'),tr('点击卷名进入该卷。各卷正文独立编页，页码前的罗马数字表示卷次。','Select a volume or any section below. Page labels include the volume number.'))
    text(44,173,tr('四卷总论　　一张表怎样用到明天','General introduction    Will the same table work tomorrow?'),10.6,inks[1],True)
    text(W-44,173,'I    v',10.5,inks[1],True,True)
    jump(2,44,155,W-44,182,starts[1]+4)
    for i in range(1,5):
        y=211+96*(i-1)
        ln(44,y-13,W-44,y-13)
        text(44,y+14,roman[i],13,inks[i],True)
        t=(zt if zh else et)[i]
        text(85,y+14,t,13 if zh else min(11.2,360/fm.stringWidth(t,'bold',1)),ink,True)
        jump(2,44,y-6,W-44,y+22,starts[i])
        for j,(a,b,target) in enumerate([('卷内目录','Contents',2),('正文','Main text',labels[i].index('1')),('术语索引','Index',len(labels[i])-1)]):
            x=85+j*122
            text(x,y+49,tr(a,b)+'   '+labels[i][target],9.5,inks[i],True)
            jump(2,x,y+30,x+115,y+57,starts[i]+target)
    ep=labelmap[4]['cap:main'][1]
    text(44,574,tr('四卷终章　　同一张表能用多久，要存多少行？','Epilogue    How long can one table serve?'),10.6,inks[4],True)
    text(W-44,574,'IV    '+ep,10.5,inks[4],True,True)
    jump(2,44,556,W-44,584,starts[4]+labels[4].index(ep))
    lines(44,607,tr('阅读时可用书签打开各节。在正文页点击外侧页码可返回本卷目录，点击内侧书名可返回本页。','Use bookmarks for sections. In the main text, select the outer page number to return to the volume contents or the inner book title to return here.'),W-88,9.5,15,muted)
    c.showPage()
    h(3,tr('跨卷对读','Reading across volumes'),tr('每行给出两个入口，依次标明卷次、命题编号和正文页码。§ 表示小节。点击编号可到原文。','Each entry gives volume, result number and printed page. The sign § denotes a subsection. Select a locator to open it.'))
    for j,(a,b,v,u,w,t) in enumerate(spans):
        y=174+j*37
        ln(44,y-21,W-44,y-21)
        title1=tr(a,b)
        text(44,y,title1,min(10.4,214/fm.stringWidth(title1,'regular',1)),ink)
        for k,(i,lbl) in enumerate([(v,u),(w,t)]):
            x=270+94*k
            num,page=labelmap[i][lbl]
            if lbl.startswith('sub:') or lbl in ('vfour:one','vfour:three','cap:five'):num='§'+num
            text(x,y,roman[i]+'   '+num+'   /   '+page,9.3,inks[i],True)
            jump(3,x-4,y-18,x+84,y+7,starts[i]+labels[i].index(page))
    lines(44,618,tr('查阅其他主题时，从各卷末尾的术语与命题索引进入。','The index at the end of each volume gives additional routes.'),400,9.3,14,muted)
    c.showPage()
    h(4,tr('术语对照','Terminology'),tr('先核对所指对象。下一页按旧字母查新记号，第六页按任务查定理。点击这里进入。','Select here for the old-to-new key on page 5. Page 6 lists shared symbols by task. Footers link to local definitions.'))
    for j,(a,b,s,t) in enumerate(concepts):
        y=178+j*58
        ln(44,y-16,W-44,y-16)
        text(44,y,tr(a,b),10.1,inks[1],True)
        if zh:text(44,y+16,b,8.4,muted)
        assert lines(166,y,tr(s,t),W-210,9.55,14.3)<=y+32
    jump(4,42,103,W-42,149,4)
    c.showPage()
    h(5,tr('新旧符号速查','Notation changes'),tr('左栏是 0.4.1 字母。每一格都可点到本版原文。按对象识别下标。','Look up a letter from 0.4.1. Select a cell for the current definition. The subscript identifies the object being counted.'))
    def typesym(x,y,name,size,col,bold=False):
        face='bold' if bold else 'regular'
        for j in re.split(r'(dT|dM|D0|H0|βv|ξv|bv|L1|L2|Vp)',name):
            if not j:continue
            if j in ['dT','dM','D0','H0','βv','ξv','bv','L1','L2','Vp']:
                text(x,y,j[0],size,col,bold)
                x+=fm.stringWidth(j[0],face,size)+.25
                text(x,y+2.45,j[1],size*.75,col,bold)
                x+=fm.stringWidth(j[1],face,size*.75)
            else:
                text(x,y,j,size,col,bold)
                x+=fm.stringWidth(j,face,size)
    rows=[
    ('n',[(2,'1','n   岗位类数','n   job classes'),(2,'7','ν   和值种数','ν   distinct sums'),(4,'E.6','ℓ   地址长','ℓ   address length')]),
    ('d',[(2,'2','Δ   总缺额','Δ   total deficit'),(2,'5','γ   配对组数','γ   pair groups'),(2,'8','ℓ   闲置槽数','ℓ   idle slots')]),
    ('r',[(2,'1','r   需求向量','r   demand'),(2,'6','κ   二元维数','κ   binary dimension'),(2,'7','ρ   普通槽数','ρ   ordinary slots')]),
    ('D',[(2,'4','D0   零类槽','D0   class-zero slots'),(2,'5','Ω   公共域','Ω   common domain'),(4,'E.3','dT   实存类数','dT   stored classes')]),
    ('H',[(2,'4','H0   锚槽','H0   anchors'),(3,'9','H   表长上限','H   row cap'),(3,'13','H   末组池','H   final pool')]),
    ('S',[(2,'1','S   工人集','S   workers'),(3,'1','T   实存表','T   stored table'),(4,'E.2','T   实存表','T   stored table')]),
    ('F',[(1,'2','F   失效名集','F   failed names'),(2,'6','A(x)   行的用名','A(x)   names used'),(4,'9','F   安全表','F   safe table')]),
    ('b',[(1,'3','βv   支撑上限','βv   support cap'),(2,'5','ξv   槽位比特','ξv   slot bit'),(4,'E.7','j   副本号','j   copy index')])]
    def dest(i,no):
        loc=labelmap[i]['loc:'+no][1]
        return starts[i]+labels[i].index(loc)
    for j,(letter,cols) in enumerate(rows):
        y=185+55*j
        ln(44,y-19,W-44,y-19)
        text(45,y+7,letter,15,ink,True)
        for col,(i,no,a,b) in enumerate(cols):
            x=86+col*121
            text(x,y,roman[i]+'  §'+no,8.6,inks[i],True)
            typesym(x,y+17,tr(a,b),9.2,ink)
            jump(5,x-2,y-14,x+115,y+25,dest(i,no))
    text(44,626,tr('下页    同一对象的跨卷写法','Next    Shared notation across volumes'),10,inks[1],True)
    jump(5,44,607,W-44,637,5)
    c.showPage()
    h(6,tr('同一对象的跨卷写法','Shared notation across volumes'),tr('每一行给出同一记号的两处用法。点卷号可对照定义，点正文页脚可查本节。','Read across each row. Select either section to open it. A key in the running foot leads to the local glossary.'))
    tasks=[
    ('T','事前存下的真实行','Stored rows chosen in advance',1,'1',3,'1'),
    ('H, A / P, F','行的漏项与占用 / 请求的要求与禁用','Row omissions and use / demands and bans',1,'8',4,'2'),
    ('bv','节点 v 在同一张表上允许的投影数','Distinct projections allowed at node v',1,'4',4,'E.2'),
    ('A(x)','行 x 使用的故障名','Failure names used by row x',1,'2',2,'6'),
    ('H, K','整表行数上限与私态数','Table cap and private state count',3,'9',4,'E.2'),
    ('L1, L2','左站、右站各自的字母数','Left and right alphabet sizes',3,'9',4,'E.2'),
    ('dM, dT','原菜单 M 和实存表 T 的占名类数','Classes on menu M and stored table T',4,'E.2',4,'E.3'),
    ('Vp','周期 p 下的最优最坏均价','Best worst-case mean for period p',3,'T2',4,'E.8')]
    for j,(sym,a,b,i,no,k,nk) in enumerate(tasks):
        y=187+j*54
        ln(44,y-23,W-44,y-23)
        typesym(44,y+4,sym,10.5,ink,True)
        lines(119,y,tr(a,b),198,9.3,13.5)
        for col,(v,sec) in enumerate([(i,no),(k,nk)]):
            x=325+col*65
            text(x,y+3,roman[v]+' §'+sec,9,inks[v],True)
            jump(6,x-4,y-17,x+59,y+17,dest(v,sec))
    text(44,625,tr('返回新旧符号速查','Return to notation changes'),10,inks[1],True)
    jump(6,44,606,W-44,636,4)
    c.showPage();c.save();f.seek(0)
    binder=PdfWriter();binder.add_metadata({'/Title':title,'/Author':'QingCaiA','/Subject':'Four-volume revision 0.4.2'})
    for p in PdfReader(f).pages:binder.add_page(p)
    for i in range(1,5):
        if len(binder.pages)<starts[i]:binder.add_blank_page(width=W,height=H)
        assert len(binder.pages)==starts[i]
        for p in docs[i].pages:binder.add_page(p,excluded_keys=('/Annots',))
    binder.set_page_label(0,5,Sl.DECIMAL,prefix=tr('总','Front '),start=1)
    for i in range(1,5):
        begin=starts[i];body=begin+labels[i].index('1')
        for a,b,style in [(begin,body-1,Sl.LOWERCASE_ROMAN),(body,ends[i],Sl.DECIMAL)]:
            binder.set_page_label(a,b,style,prefix=roman[i]+'-',start=1)
        if i!=4 and starts[i+1]>ends[i]+1:
            binder.set_page_label(ends[i]+1,ends[i]+1,prefix=' ')
    for j,t in enumerate(tr(['合订本','总目录','跨卷对读','术语对照','新旧符号速查','同一对象的跨卷写法'],['Title','Contents','Reading across volumes','Terminology','Notation changes','Shared notation'])):
        binder.add_outline_item(t,j,bold=j==1)
    def key(s):return NameObject('/'+s)
    def attach(p,rect,q,args=None):
        a=DictionaryObject({key('Subtype'):key('Link'),key('Type'):key('Annot'),key('Rect'):ArrayObject([FloatObject(float(v)) for v in rect]),key('Border'):ArrayObject([NumberObject(0)]*3)})
        if q is not None:
            arr=ArrayObject([binder.pages[q].indirect_reference]+([key('Fit')] if not args else list(args)))
            a[key('Dest')]=arr
        else:a[key('A')]=args.clone(binder)
        pg=binder.pages[p]
        if '/Annots' not in pg:pg[key('Annots')]=ArrayObject()
        pg['/Annots'].append(binder._add_object(a))
    for l in links:attach(*l)
    count=Counter()
    for i,r in docs.items():
        off=starts[i]
        title1=roman[i]+'    '+(zt if zh else et)[i]
        par=binder.add_outline_item(title1,off,bold=True,is_open=False)
        def add(outlines,parent):
            last=parent
            for el in outlines:
                if isinstance(el,list):add(el,last)
                else:
                    num=r.get_destination_page_number(el)
                    assert num>=0
                    last=binder.add_outline_item(el.title,off+num,parent=parent,is_open=False)
        for el in r.outline:
            add(el if isinstance(el,list) else [el],par)
        dest=r.named_destinations
        for j,page in enumerate(r.pages):
            for a in page.get('/Annots',[]):
                d=a.get_object()
                rect=d['/Rect'];act=d['/A']
                if act['/S']=='/GoTo':
                    destobj=dest[act['/D']]
                    num=r.get_destination_page_number(destobj)
                    assert 0<=num<len(r.pages)
                    attach(off+j,rect,off+num,destobj.dest_array[1:])
                else:
                    assert act['/S']=='/URI'
                    attach(off+j,rect,None,act)
                count[act['/S']]+=1
            if j>=2:
                outerLeft=(j%2==1)
                attach(off+j,([42,20,106,51] if outerLeft else [W-106,20,W-42,51]),off+2)

    binder.page_mode='/UseOutlines'
    name=home/tr('RAM-zh.pdf','RAM-en.pdf')
    binder.write(name)
    print(name.name,len(binder.pages),count,starts)
if __name__=='__main__':
    for z in (True,False):build(z)

